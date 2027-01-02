// Reciter playback engine — one shared <audio> element, one thing plays at a time.
//
// Sources (both verified serving audio/mpeg, deterministic URLs — no per-play API calls):
//  - full ayah: the QDC gapless per-SURAH file (same recording the segment timings below
//      describe, so word-sync is exact): https://download.quranicaudio.com/qdc/…
//      played by seeking to the verse's timestamp_from — this is how quran.com itself
//      plays. Falls back to per-ayah files when the timings API is unreachable:
//      https://cdn.islamic.network/quran/audio/128/ar.alafasy/{globalAyahNumber}.mp3
//      ({N} = 1..6236 counting from 1:1, computed locally from SURAH_META).
//  - single word: Quran.com's legacy word-by-word CDN set (fixed reciter, not Alafasy)
//      https://audio.qurancdn.com/wbw/{sss}_{aaa}_{www}.mp3
//    where www is the word's ordinal among the ayah's REAL words only — end/pause marker
//    positions 404 (verified), which matches how the app already filters words.
(function(window){
  "use strict";

  var AYAH_CDN = "https://cdn.islamic.network/quran/audio/128/ar.alafasy/";
  var WORD_CDN = "https://audio.qurancdn.com/wbw/";
  var TIMINGS_URL = "https://api.quran.com/api/qdc/audio/reciters/7/audio_files?chapter=";
  var LOCAL_TIMINGS_DIR = "data/timings/";
  var LOCAL_SURAH_AUDIO_DIR = "data/audio/surah/";
  var LOCAL_AYAH_AUDIO_DIR = "data/audio/ayah/";
  var LOCAL_WORD_AUDIO_DIR = "data/audio/wbw/";

  function pad3(n){
    return (n < 10 ? "00" : n < 100 ? "0" : "") + n;
  }

  // cumulative ayah count per surah, built once from SURAH_META (surah N's first ayah =
  // offset[N-1] + 1) — the global numbering the Islamic Network CDN keys its files by
  var ayahOffsets = (function(){
    var offsets = [0];
    for (var i = 0; i < SURAH_META.length; i++) offsets.push(offsets[i] + SURAH_META[i][5]);
    return offsets;
  })();

  function globalAyahNumber(surah, ayah){
    return ayahOffsets[surah - 1] + ayah;
  }

  function ayahAudioUrl(surah, ayah){
    return AYAH_CDN + globalAyahNumber(surah, ayah) + ".mp3";
  }

  function localAyahAudioUrl(surah, ayah){
    return LOCAL_AYAH_AUDIO_DIR + globalAyahNumber(surah, ayah) + ".mp3";
  }

  function wordAudioUrl(surah, ayah, wordOrdinal){
    return WORD_CDN + pad3(surah) + "_" + pad3(ayah) + "_" + pad3(wordOrdinal) + ".mp3";
  }

  function localWordAudioUrl(surah, ayah, wordOrdinal){
    return LOCAL_WORD_AUDIO_DIR + pad3(surah) + "_" + pad3(ayah) + "_" + pad3(wordOrdinal) + ".mp3";
  }

  function localSurahAudioUrl(surah){
    return LOCAL_SURAH_AUDIO_DIR + pad3(surah) + ".mp3";
  }

  var el = null; // the shared <audio>, created lazily
  var playToken = 0; // bump on every new play/stop so stale 'ended'/'error' handlers no-op
  var playCallSeq = 0; // guards the async timings lookup in playAyah against a newer tap

  function ensureEl(){
    if (el) return el;
    el = document.createElement("audio");
    el.preload = "auto";
    document.body.appendChild(el);
    return el;
  }

  // ---- verse timings (Quran.com's QDC segments API) ----
  // Alafasy murattal is reciter id 7 there (coincidentally the same number as the legacy
  // v4 recitations id). Each verse carries segments [wordPosition, startMs, endMs],
  // ABSOLUTE in the surah's gapless file whose URL rides along in the same response.
  // Failures are cached as null — never refetched per ayah.
  var timingsCache = Object.create(null); // surah -> {url, verses} | null

  // QDC's surah 82 gapless file (129.88s, Mishary Alafasy) does not match its
  // verse_timings JSON (111.63s, generated from EveryAyah's surah 82 set which is a
  // different reciter). Remapping each verse's [from, to] and proportionally scaling its
  // word segments into the actual Mishary boundaries keeps the real Mishary voice,
  // plays ayah 19 in full, and stays synced with the karaoke cursor.
  var SURAH_82_BOUNDS = [
    0, 5400, 10000, 13420, 16900, 23200, 33920, 38880, 48260, 54100,
    60680, 65800, 71160, 77760, 84420, 89840, 97680, 105860, 115240, 129880
  ];

  function remapSurahTimings(verses, bounds){
    if (verses.length !== bounds.length - 1) return verses;
    return verses.map(function(vt, i){
      var oldFrom = vt.timestamp_from, oldTo = vt.timestamp_to;
      var oldSpan = Math.max(1, oldTo - oldFrom);
      var newFrom = bounds[i], newTo = bounds[i + 1];
      var newSpan = newTo - newFrom;
      var segs = Array.isArray(vt.segments) ? vt.segments.reduce(function(acc, s){
        if (!Array.isArray(s) || s.length < 2) return acc;
        var e2 = s.length >= 3 ? s[2] : s[1];
        var s1 = Math.round(newFrom + ((s[1] - oldFrom) / oldSpan) * newSpan);
        var s2 = Math.round(newFrom + ((e2 - oldFrom) / oldSpan) * newSpan);
        s1 = Math.max(newFrom, Math.min(newTo, s1));
        s2 = Math.max(s1, Math.min(newTo, s2));
        acc.push([s[0], s1, s2]);
        return acc;
      }, []) : vt.segments;
      return {
        verse_key: vt.verse_key,
        timestamp_from: newFrom,
        timestamp_to: newTo,
        duration: newSpan,
        segments: segs
      };
    });
  }

  // QDC's surah 14 (Ibrahim) has a corrupt 131ms duration on 14:17 (actual ~26.2s),
  // cumulative segment drift up to +1.9s across 14:7..14:40, and a 2.86s end overshoot
  // on 14:52. Remapping each ayah's own segment span into the measured 14.mp3 boundaries
  // restores full playback of 14:17 and exact karaoke sync across all 52 ayahs.
  var SURAH_14_BOUNDS = [
    0, 21580, 35320, 56030, 79190, 106820, 143290, 158800, 176280, 229790,
    276190, 321200, 345750, 370980, 384180, 391180, 405290, 431480, 457250, 473610,
    479250, 536830, 597390, 629200, 651370, 668760, 688430, 715230, 728550, 740570,
    758500, 792170, 823370, 838110, 861180, 876340, 900260, 939340, 958480, 976110,
    988980, 1001010, 1021730, 1034360, 1075150, 1096600, 1115460, 1130580, 1145870, 1155990,
    1174320, 1187930, 1213574
  ];

  function remapSurah14Timings(verses){
    if (verses.length !== SURAH_14_BOUNDS.length - 1) return verses;
    return verses.map(function(vt, i){
      var newFrom = SURAH_14_BOUNDS[i], newTo = SURAH_14_BOUNDS[i + 1];
      var newSpan = newTo - newFrom;
      var segs = vt.segments;
      if (Array.isArray(vt.segments)){
        var valid = [];
        var sMin = Infinity, sMax = -Infinity;
        for (var j = 0; j < vt.segments.length; j++){
          var s = vt.segments[j];
          if (!Array.isArray(s) || s.length < 2) continue;
          var a = s[1], b = s.length >= 3 ? s[2] : s[1];
          if (a < sMin) sMin = a;
          if (b > sMax) sMax = b;
          valid.push([s[0], a, b]);
        }
        var oldSpan = Math.max(1, sMax - sMin);
        segs = valid.map(function(s){
          var s1 = Math.round(newFrom + ((s[1] - sMin) / oldSpan) * newSpan);
          var s2 = Math.round(newFrom + ((s[2] - sMin) / oldSpan) * newSpan);
          s1 = Math.max(newFrom, Math.min(newTo, s1));
          s2 = Math.max(s1, Math.min(newTo, s2));
          return [s[0], s1, s2];
        });
      }
      return {
        verse_key: vt.verse_key,
        timestamp_from: newFrom,
        timestamp_to: newTo,
        duration: newSpan,
        segments: segs
      };
    });
  }

  // QDC's surah 60 (Al-Mumtahanah) shifts 60:12 backward by 5.57s (overlapping 60:11 and
  // leaving a 6.07s gap before 60:13) and shifts all 60:13 word segments backward by 50.5s.
  function remapSurah60Timings(verses){
    if (verses.length !== 13) return verses;
    return verses.map(function(vt, i){
      if (i !== 11 && i !== 12) return vt;
      var newFrom = i === 11 ? 370440 : 420800;
      var newTo = i === 11 ? 420790 : 446460;
      var segs = vt.segments;
      if (Array.isArray(vt.segments)){
        var valid = [];
        for (var j = 0; j < vt.segments.length; j++){
          var s = vt.segments[j];
          if (!Array.isArray(s) || s.length < 2) continue;
          valid.push([s[0], s[1], s.length >= 3 ? s[2] : s[1]]);
        }
        if (valid.length){
          var sMin = valid[0][1], sMax = valid[valid.length - 1][2];
          var oldSpan = Math.max(1, sMax - sMin);
          var newSpan = newTo - newFrom;
          var ordShift = (i === 11 && valid[0][0] === 0) ? 1 : 0;
          segs = valid.map(function(s){
            var s1 = Math.round(newFrom + ((s[1] - sMin) / oldSpan) * newSpan);
            var s2 = Math.round(newFrom + ((s[2] - sMin) / oldSpan) * newSpan);
            s1 = Math.max(newFrom, Math.min(newTo, s1));
            s2 = Math.max(s1, Math.min(newTo, s2));
            return [s[0] + ordShift, s1, s2];
          });
        }
      }
      return {
        verse_key: vt.verse_key,
        timestamp_from: newFrom,
        timestamp_to: newTo,
        duration: newTo - newFrom,
        segments: segs
      };
    });
  }

  // QDC's surah 78 (An-Naba) gapless MP3 is a different Mishary recording (278.06s, reverb)
  // than the EveryAyah set its verse_timings JSON describes (277.39s), causing +0.7s..+3.4s
  // drift across ayahs 2..40 while evading the >3s total-duration check.
  var SURAH_78_BOUNDS = [
    0, 7640, 13260, 19220, 24200, 31060, 35360, 38680, 42580, 46860,
    50640, 55600, 61780, 67140, 77200, 82680, 87200, 92980, 99720, 106600,
    112060, 118800, 121580, 127750, 134640, 139800, 145080, 151400, 156680, 161940,
    168480, 173400, 178320, 181600, 185140, 192440, 202040, 215900, 232660, 244380,
    278060
  ];

  // QDC's surah 37 (As-Saffat) gapless MP3 trims ~26ms (1 MP3 frame) per ayah compared
  // to its verse_timings JSON, causing cumulative drift up to -3.65s by ayah 151, while
  // 37:152 in QDC has broken segments from EveryAyah's 19.8s 151+152 file and skips the
  // 2.9s ibtida repeat (مِنْ إِفْكِهِمْ لَيَقُولُونَ) before وَلَدَ ٱللَّهُ, jumping drift to -0.69s
  // at 37:153 and drifting again to -1.51s at 37:182. Shifting each ayah's verse bounds
  // and segments to its measured onset in 37.mp3 (and supplying exact 4-word segments for
  // 37:152) keeps both gapless and per-ayah fallback karaoke synced throughout the surah.
  var SURAH_37_STARTS = [
    130, 7000, 10390, 13710, 17890, 26090, 35990, 43010, 52840, 58810,
    66710, 80970, 85770, 91450, 98040, 108900, 121260, 128380, 135240, 147070,
    154890, 165220, 175070, 184460, 192720, 198390, 205360, 215890, 226470, 232930,
    249430, 261030, 269790, 278880, 286480, 301600, 314740, 324090, 332870, 341040,
    347230, 356410, 363550, 370220, 376460, 385260, 393170, 402490, 409430, 418530,
    428490, 438980, 446560, 457790, 464730, 472870, 480340, 488910, 494170, 502150,
    509360, 516520, 524970, 532930, 542870, 550170, 560090, 570120, 578250, 590860,
    598980, 605050, 612950, 621890, 629360, 638070, 645430, 652070, 658000, 664720,
    671840, 678390, 684910, 692390, 701130, 709160, 716900, 724480, 731110, 736590,
    741640, 750610, 756670, 763540, 770610, 776330, 782570, 790970, 799610, 807620,
    812910, 818850, 854620, 863770, 872710, 883170, 891830, 897530, 903660, 910790,
    916160, 923040, 931570, 950670, 957560, 965670, 972100, 978590, 984680, 991010,
    997220, 1004500, 1012540, 1018710, 1026520, 1034670, 1044120, 1051460, 1056970, 1062410,
    1069030, 1075510, 1081990, 1088180, 1096170, 1102690, 1109050, 1117580, 1125560, 1131810,
    1137320, 1142870, 1148450, 1157060, 1165430, 1173840, 1182980, 1190530, 1198150, 1205910,
    1216030, 1229020, 1235870, 1241270, 1246500, 1251510, 1257560, 1265750, 1279980, 1286760,
    1292970, 1298790, 1306650, 1312300, 1322920, 1332750, 1339090, 1345170, 1353650, 1360690,
    1366900, 1374240, 1381290, 1388520, 1394060, 1399810, 1405990, 1416260, 1422090, 1427570,
    1435480, 1440820
  ];
  var SURAH_37_151_END = 1226114;
  var SURAH_37_182_END = 1447850;
  var SURAH_37_152_SEGMENTS = [
    [1, 1229020, 1229680],
    [2, 1229680, 1230620],
    [3, 1230620, 1232400],
    [4, 1232400, 1235870]
  ];

  function remapSurah37Timings(verses){
    if (verses.length !== SURAH_37_STARTS.length) return verses;
    return verses.map(function(vt, i){
      var oldFrom = vt.timestamp_from;
      var newFrom = SURAH_37_STARTS[i];
      var newTo = i === 150 ? SURAH_37_151_END : (i === 181 ? SURAH_37_182_END : SURAH_37_STARTS[i + 1]);
      var segs;
      if (i === 151){
        segs = SURAH_37_152_SEGMENTS.map(function(s){ return [s[0], s[1], s[2]]; });
      } else if (Array.isArray(vt.segments)){
        var delta = newFrom - oldFrom;
        segs = [];
        for (var j = 0; j < vt.segments.length; j++){
          var s = vt.segments[j];
          if (!Array.isArray(s) || s.length < 2) continue;
          var s1 = Math.round(s[1] + delta);
          var s2 = Math.round((s.length >= 3 ? s[2] : s[1]) + delta);
          if (s1 > newTo) s1 = newTo;
          if (s2 > newTo) s2 = newTo;
          if (s2 < s1) s2 = s1;
          segs.push([s[0], s1, s2]);
        }
      } else {
        segs = vt.segments;
      }
      return {
        verse_key: vt.verse_key,
        timestamp_from: newFrom,
        timestamp_to: newTo,
        duration: newTo - newFrom,
        segments: segs
      };
    });
  }

  var offlineManifest = null;

  function getOfflineManifest(){
    if (window.__mushafOfflineManifestPromise){
      return window.__mushafOfflineManifestPromise.then(function(m){
        offlineManifest = m || {};
        return offlineManifest;
      });
    }
    var h = window.location.hostname || "";
    var p = window.location.protocol || "";
    var isLocal = (p === "file:" || p === "capacitor:" ||
      h === "localhost" || h === "127.0.0.1" || h === "[::1]" || h === "::1" ||
      /^192\.168\./.test(h) || /^10\./.test(h) || /^172\.(1[6-9]|2\d|3[01])\./.test(h) ||
      /\.local$/i.test(h));
    if (!isLocal){
      window.__mushafOfflineManifestPromise = Promise.resolve({});
    } else {
      window.__mushafOfflineManifestPromise = fetch("data/offline-manifest.json")
        .then(function(r){ return r.ok ? r.json() : {}; })
        .catch(function(){ return {}; });
    }
    return window.__mushafOfflineManifestPromise.then(function(m){
      offlineManifest = m || {};
      return offlineManifest;
    });
  }
  getOfflineManifest();

  function loadTimings(surah){
    if (timingsCache[surah] !== undefined) return Promise.resolve(timingsCache[surah]);
    function parseTimings(j){
      var f = j && j.audio_files && j.audio_files[0];
      var verses = (f && Array.isArray(f.verse_timings) && f.verse_timings.length)
        ? f.verse_timings
        : null;
      if (verses && surah === 14 && verses.length === 52 &&
          ((verses[16].timestamp_to - verses[16].timestamp_from) < 5000 ||
           verses[51].timestamp_to > 1215000)){
        verses = remapSurah14Timings(verses);
      } else if (verses && surah === 37 && verses.length === 182 &&
          verses[150].timestamp_from > 1218000){
        verses = remapSurah37Timings(verses);
      } else if (verses && surah === 60 && verses.length === 13 &&
          verses[11].timestamp_from < verses[10].timestamp_to - 1000){
        verses = remapSurah60Timings(verses);
      } else if (verses && surah === 78 && verses.length === 40 &&
          verses[9].timestamp_from < 45500){
        verses = remapSurahTimings(verses, SURAH_78_BOUNDS);
      } else if (verses && surah === 82 && verses.length === 19 &&
          verses[18].timestamp_to < 120000){
        verses = remapSurahTimings(verses, SURAH_82_BOUNDS);
      }
      timingsCache[surah] = verses ? { url: f.audio_url, verses: verses } : null;
      return timingsCache[surah];
    }
    function fetchRemoteTimings(){
      return fetch(TIMINGS_URL + surah + "&segments=true")
        .then(function(r){ return r.ok ? r.json() : null; })
        .then(parseTimings)
        .catch(function(){ timingsCache[surah] = null; return null; });
    }
    return getOfflineManifest().then(function(m){
      if (!m.timings) return fetchRemoteTimings();
      return fetch(LOCAL_TIMINGS_DIR + pad3(surah) + ".json")
        .then(function(r){ return r.ok ? r.json() : Promise.reject(); })
        .then(parseTimings)
        .catch(fetchRemoteTimings);
    });
  }

  function playUrl(url, onEnd, onError, fallbackUrl){
    var a = ensureEl();
    playToken++;
    var token = playToken;
    var usedFallback = false;
    gaplessNow = null;
    gaplessSrc = "";
    gaplessReady = false;
    a.pause();
    a.ontimeupdate = null; // a stale gapless watchdog must not double-fire on this play
    a.src = url;
    a.playbackRate = speed;
    a.onended = function(){ if (token === playToken && onEnd) onEnd(); };
    // a load failure surfaces here (404, offline); the caller decides whether it's fatal or
    // just skipped — only a missing onError falls back to advancing like a normal end
    a.onerror = function(){
      if (token !== playToken) return;
      if (!usedFallback && fallbackUrl){
        usedFallback = true;
        a.src = fallbackUrl;
        a.playbackRate = speed;
        var pf = a.play();
        if (pf && pf.catch) pf.catch(function(){});
        return;
      }
      if (onError) onError();
      else if (onEnd) onEnd();
    };
    // play() returns a promise that rejects when a subsequent pause()/src-swap interrupts a
    // still-loading play (the normal case when a new tap cuts the previous one short) —
    // swallow it so it never surfaces as an unhandled rejection
    var p = a.play();
    if (p && p.catch) p.catch(function(){});
    return token;
  }

  // ---- gapless per-surah playback (the sync-exact path) ----
  // The element loads the surah's gapless file once, then each ayah is a seek to the
  // verse's timestamp_from; a timeupdate watchdog ends it at timestamp_to ('ended' only
  // fires at the file's very end, so verse boundaries are ours to enforce). Karaoke reads
  // currentTime directly against the SAME absolute segment times — zero drift possible.
  var gaplessNow = null; // {surah} while the element plays a gapless file
  var gaplessSrc = ""; // the url currently loaded into the element, "" when per-file
  var gaplessReady = false; // true once loadedmetadata passed duration validation for gaplessSrc

  function playGaplessAyah(surah, ayah, timings, onEnd, onError, seamlessNext, chainEntry){
    var a = ensureEl();
    var vt = timings.verses[ayah - 1];
    playToken++;
    var token = playToken;
    gaplessNow = { surah: surah };
    // verse boundaries sit at from−40/to−40, contiguous in the gapless stream. A wider
    // pre-roll used to replay the boundary region — including the first syllable of ayat
    // whose word marks start slightly before their verse_from — audibly doubling every
    // ayah's opening ("al-alladzi…"). −40 still covers the observed early marks.
    var from = Math.max(0, vt.timestamp_from - 40);
    var to = vt.timestamp_to;
    var finished = false;

    // seamless chaining: for a mid-range verse whose successor continues the same stream,
    // the watchdog crossing to−40 does NOT pause/seek/play — the element just rolls
    // through the boundary and the next call re-arms the watchdog (see the seamless entry
    // below). pausing and re-playing the SAME position made mobile Chrome flush and
    // replay its decoded-audio buffer, doubling every ayah's opening even though the
    // event trace looked perfect.
    function finish(){
      if (finished || token !== playToken) return;
      finished = true;
      if (!seamlessNext) a.pause();
      if (onEnd) onEnd();
    }

    // (re)arm the boundary watchdog — 'timeupdate' alone fires only every ~250ms, letting
    // a verse end overshoot into the next verse's opening; the 60ms poll lands it tight
    function arm(){
      var pollIv = setInterval(function(){
        if (token !== playToken || finished){ clearInterval(pollIv); return; }
        if (a.seeking) return;
        if (a.currentTime * 1000 >= to - 40){ clearInterval(pollIv); finish(); }
      }, 60);
      // if the last ayah's timestamp_to sits past the file's actual duration, the time
      // threshold never triggers — 'ended' ensures playback still finishes cleanly
      a.onended = function(){
        if (token !== playToken) return;
        clearInterval(pollIv);
        finish();
      };
      a.ontimeupdate = function(){
        if (token !== playToken || a.seeking) return;
        if (a.currentTime * 1000 >= to - 40){ clearInterval(pollIv); finish(); }
      };
      a.onerror = function(){
        if (token !== playToken) return;
        clearInterval(pollIv);
        gaplessSrc = "";
        gaplessReady = false;
        gaplessNow = null;
        if (onError) onError();
        else if (onEnd) onEnd();
      };
    }

    // the previous verse's watchdog just crossed into this one and left the element
    // rolling right here — re-arm only, no seek, no play, no pause
    if (chainEntry){
      arm();
      return;
    }

    function begin(){
      if (token !== playToken) return;
      // pause & clear old boundary handlers BEFORE seeking so the previous ayah never bleeds
      // while seeking and a stale pre-seek currentTime (e.g. jumping backward from a later
      // ayah) can never falsely trip the new ayah's watchdog before the seek lands.
      a.pause();
      a.ontimeupdate = null;
      a.onended = null;
      a.playbackRate = speed;
      var targetSec = from / 1000;
      var went = false;
      var guard = null;
      function onSeeked(){
        a.removeEventListener("seeked", onSeeked);
        go();
      }
      function go(){
        if (went || token !== playToken) return;
        went = true;
        clearTimeout(guard);
        a.removeEventListener("seeked", onSeeked);
        if (rangeQueue && rangeQueue.paused) return; // pauseRange raced the seek
        arm();
        var p = a.play();
        if (p && p.catch) p.catch(function(){});
      }
      // play only once the seek has actually landed — calling play() on a pending seek
      // lets mobile Chrome render from the OLD position first, replaying the boundary
      // audio before the jump (a safety timeout covers same-position seeks that fire no
      // 'seeked' event; skip the wait when already sitting at targetSec and not ended)
      if (!a.ended && Math.abs(a.currentTime - targetSec) < 0.01){
        go();
      } else {
        guard = setTimeout(go, 350);
        a.addEventListener("seeked", onSeeked);
        a.currentTime = targetSec;
      }
    }

    function onMetadataReady(){
      if (token !== playToken) return;
      // verify the gapless MP3 matches the QDC timings recording (e.g. QDC's surah 82
      // file is a different 129.9s recording while its timings expect 111.6s, causing
      // severe cursor desync and cutting off the last ayah). Fall back to the per-ayah
      // CDN files, which match the QDC segment durations, while keeping timings cached
      // for relative karaoke sync.
      var lastVt = timings.verses[timings.verses.length - 1];
      var expectedSec = lastVt ? lastVt.timestamp_to / 1000 : 0;
      if (isFinite(a.duration) && a.duration > 0 && expectedSec > 0 &&
          Math.abs(a.duration - expectedSec) > 3){
        timings.gaplessBad = true;
        gaplessSrc = "";
        gaplessReady = false;
        gaplessNow = null;
        playUrl(
          offlineManifest && offlineManifest.audioAyah ? localAyahAudioUrl(surah, ayah) : ayahAudioUrl(surah, ayah),
          onEnd, onError, ayahAudioUrl(surah, ayah)
        );
        return;
      }
      gaplessReady = true;
      begin();
    }

    var useLocalSurah = !timings.localMissing && !!(offlineManifest && offlineManifest.audioSurah);
    var targetUrl = useLocalSurah ? localSurahAudioUrl(surah) : timings.url;

    function waitForMeta(){
      a.onended = null;
      a.ontimeupdate = null;
      a.onerror = function(){
        if (token !== playToken) return;
        if (useLocalSurah && !timings.localMissing){
          timings.localMissing = true;
          useLocalSurah = false;
          gaplessSrc = timings.url;
          gaplessReady = false;
          waitForMeta();
          a.src = timings.url;
          return;
        }
        gaplessSrc = "";
        gaplessReady = false;
        gaplessNow = null;
        if (onError) onError();
        else if (onEnd) onEnd();
      };
      a.addEventListener("loadedmetadata", function onMeta(){
        a.removeEventListener("loadedmetadata", onMeta);
        onMetadataReady();
      });
    }

    if (gaplessSrc !== targetUrl){
      gaplessSrc = targetUrl;
      gaplessReady = false;
      waitForMeta();
      a.src = targetUrl;
    } else if (!gaplessReady){
      if (a.readyState >= 1) onMetadataReady();
      else waitForMeta();
    } else if (a.readyState < 1){
      waitForMeta();
    } else {
      begin();
    }
  }

  var speed = 1;
  var rangeQueue = null; // active range playback: {surah, from, to, repeat, ayah, rep, token, paused, errStreak, pending, gapless}

  window.Reciter = {
    // verse timings for a surah (shared with the karaoke feature — one fetch, one cache).
    // Resolves {url, verses} or null; verses[ayah-1] = {timestamp_from, timestamp_to, segments}
    timings: function(surah){ return loadTimings(surah); },

    // truthy {surah} while the shared element is playing that surah's gapless file —
    // karaoke uses ABSOLUTE segment times in that mode, verse_from-relative otherwise
    playingGapless: function(){ return gaplessNow; },

    // full-ayah playback: gapless when timings are reachable, per-ayah file otherwise
    playAyah: function(surah, ayah, onEnd, onError){
      ensureEl(); // keep element initialized synchronously inside user gesture
      rangeQueue = null; // a tap-play always interrupts an active range
      var call = ++playCallSeq;
      function launch(t){
        if (call !== playCallSeq) return; // superseded by a newer play request
        if (t && !t.gaplessBad && t.verses[ayah - 1]) playGaplessAyah(surah, ayah, t, onEnd, onError);
        else playUrl(
          offlineManifest && offlineManifest.audioAyah ? localAyahAudioUrl(surah, ayah) : ayahAudioUrl(surah, ayah),
          onEnd, onError, ayahAudioUrl(surah, ayah)
        );
      }
      if (timingsCache[surah] !== undefined) launch(timingsCache[surah]);
      else loadTimings(surah).then(launch);
    },
    // single-word playback (word-by-word CDN set)
    playWord: function(surah, ayah, wordOrdinal, onEnd, onError){
      rangeQueue = null;
      playCallSeq++; // cancel any in-flight async playAyah timings lookup
      var wUrl = wordAudioUrl(surah, ayah, wordOrdinal);
      return playUrl(
        offlineManifest && offlineManifest.audioWbw ? localWordAudioUrl(surah, ayah, wordOrdinal) : wUrl,
        onEnd, onError, wUrl
      );
    },
    stop: function(){
      rangeQueue = null;
      playCallSeq++;
      playToken++;
      if (el){
        el.pause();
        el.ontimeupdate = null;
        el.onended = null;
        el.onerror = null;
        el.removeAttribute("src");
        el.load();
      }
      gaplessNow = null;
      gaplessSrc = "";
      gaplessReady = false;
    },
    setSpeed: function(rate){
      speed = rate;
      if (el) el.playbackRate = rate;
    },
    getSpeed: function(){ return speed; },

    // ---- range playback: ayahs from..to of one surah, repeated `repeat` times ----
    // mode "ayah": each ayah repeats `repeat` times before moving on (1,1,2,2,…).
    // mode "range": the whole from..to pass repeats (1…N,1…N,…) — `repeat` passes.
    // onProgress(ayah, rep) fires when an ayah starts; rep = per-ayah repetition or
    // the range pass number, per mode. onDone() when the whole range finishes (or is
    // stopped). A failed ayah is skipped, but three failures in a row (offline / CDN
    // down) abort the range via onError instead of burning through it.
    startRange: function(surah, from, to, repeat, mode, onProgress, onDone, onError){
      playCallSeq++;
      playToken++;
      mode = mode === "range" ? "range" : "ayah";
      rangeQueue = { surah: surah, from: from, to: to, repeat: repeat, mode: mode, pass: 1, ayah: from, rep: 1, paused: false, errStreak: 0, pending: true, gapless: null, rolled: false };
      var queue = rangeQueue;

      function step(){
        if (rangeQueue !== queue) return;
        onProgress(queue.ayah, queue.mode === "range" ? queue.pass : queue.rep);
        var vt = queue.gapless && !queue.gapless.gaplessBad && queue.gapless.verses[queue.ayah - 1];
        function advance(){
          if (rangeQueue !== queue) return;
          if (queue.mode === "range"){
            if (queue.ayah < queue.to){ queue.ayah++; }
            else if (queue.pass < queue.repeat){ queue.pass++; queue.ayah = queue.from; }
            else { rangeQueue = null; onDone(); return; }
            queue.rep = 1;
          }
          else if (queue.rep < queue.repeat){ queue.rep++; }
          else if (queue.ayah < queue.to){ queue.ayah++; queue.rep = 1; }
          else { rangeQueue = null; onDone(); return; }
          step();
        }
        function onFail(){
          queue.errStreak++;
          if (queue.errStreak >= 3){ rangeQueue = null; if (onError) onError(); return; }
          advance();
        }
        if (vt){
          // mid-range with no repeat left: the next verse continues the same gapless
          // stream — chain it seamlessly (no pause/seek/play at the boundary, see
          // playGaplessAyah). queue.rolled records that the element is still rolling
          // from the previous verse's seamless finish, so the next call re-arms only.
          // Per-ayah: chain on the ayah's last repetition when a next ayah follows.
          // Range: chain while the pass still has a next ayah; the wrap back to
          // `from` and the final pass are not stream-contiguous — real seek there.
          var chainNext = queue.mode === "range"
            ? queue.ayah < queue.to
            : (queue.rep >= queue.repeat && queue.ayah < queue.to);
          var entry = queue.rolled ? "chain" : undefined;
          playGaplessAyah(queue.surah, queue.ayah, queue.gapless,
            function(){ queue.errStreak = 0; advance(); }, onFail,
            chainNext, entry);
          queue.rolled = chainNext;
        } else {
          // fallback per-file path: warm the next ayah while this one plays
          queue.rolled = false;
          var nextIsRepeat = queue.mode !== "range" && queue.rep < queue.repeat;
          var wrap = queue.mode === "range" && queue.ayah >= queue.to && queue.pass < queue.repeat;
          if (nextIsRepeat || queue.ayah < queue.to || wrap) {
            preload(ayahAudioUrl(surah, nextIsRepeat ? queue.ayah : (queue.ayah < queue.to ? queue.ayah + 1 : queue.from)));
          }
          playUrl(
            offlineManifest && offlineManifest.audioAyah ? localAyahAudioUrl(surah, queue.ayah) : ayahAudioUrl(surah, queue.ayah),
            function(){ queue.errStreak = 0; advance(); }, onFail, ayahAudioUrl(surah, queue.ayah)
          );
        }
      }

      // the queue exists immediately (silent-reveal guards + UI depend on rangeActive),
      // but playback waits for the timings lookup so the very first ayah can be gapless
      queue.restep = step; // replayRangeAyah re-runs the current ayah through this
      loadTimings(surah).then(function(t){
        if (rangeQueue !== queue) return;
        queue.pending = false;
        queue.gapless = t;
        step();
      });
      return queue;
    },
    rangeActive: function(){ return !!rangeQueue; },
    rangePaused: function(){ return !!(rangeQueue && rangeQueue.paused); },
    pauseRange: function(){
      if (rangeQueue && el){ rangeQueue.paused = true; el.pause(); }
    },
    resumeRange: function(){
      if (rangeQueue && rangeQueue.paused){ rangeQueue.paused = false; el.play().catch(function(){}); }
    },
    // restart the range's CURRENT ayah from its top — the "ulangi ayat ini" tap. Works
    // mid-play or while paused; resets the seamless-chain state so the engine re-seeks
    // (a chain entry would just re-arm the watchdog where the element happens to sit).
    replayRangeAyah: function(){
      var q = rangeQueue;
      if (!q || q.pending || !q.restep) return;
      q.rolled = false;
      q.paused = false;
      q.restep();
    },
    stopRange: function(){
      if (!rangeQueue) return;
      rangeQueue = null;
      playCallSeq++;
      playToken++;
      if (el){
        el.pause();
        el.ontimeupdate = null;
        el.onended = null;
        el.onerror = null;
        el.removeAttribute("src");
        el.load();
      }
      gaplessNow = null;
      gaplessSrc = "";
      gaplessReady = false;
    },

    // test/inspection hooks (used by the browser-tool verification, muted so autoplay
    // policies don't block headless play)
    _el: function(){ return ensureEl(); },
    _urls: { ayah: ayahAudioUrl, word: wordAudioUrl, global: globalAyahNumber }
  };

  // prefetch helper — warm the browser's HTTP cache for the next ayah on the fallback
  // per-file path (gapless needs no prefetch: one file serves the whole surah)
  function preload(url){
    var pre = new Audio();
    pre.preload = "auto";
    pre.src = url;
  }
})(window);
