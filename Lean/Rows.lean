import Data
namespace P278.Bridge
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem t0x7 : (List.range' 0 7).all good = true := by decide +kernel
theorem t7x14 : (List.range' 7 7).all good = true := by decide +kernel
theorem t0x14 : (List.range' 0 14).all good = true := by
  change ((List.range' 0 7) ++ (List.range' 7 7)).all good = true
  rw [List.all_append,t0x7,t7x14]; rfl
theorem t14x21 : (List.range' 14 7).all good = true := by decide +kernel
theorem t21x29 : (List.range' 21 8).all good = true := by decide +kernel
theorem t14x29 : (List.range' 14 15).all good = true := by
  change ((List.range' 14 7) ++ (List.range' 21 8)).all good = true
  rw [List.all_append,t14x21,t21x29]; rfl
theorem t0x29 : (List.range' 0 29).all good = true := by
  change ((List.range' 0 14) ++ (List.range' 14 15)).all good = true
  rw [List.all_append,t0x14,t14x29]; rfl
theorem t29x36 : (List.range' 29 7).all good = true := by decide +kernel
theorem t36x43 : (List.range' 36 7).all good = true := by decide +kernel
theorem t29x43 : (List.range' 29 14).all good = true := by
  change ((List.range' 29 7) ++ (List.range' 36 7)).all good = true
  rw [List.all_append,t29x36,t36x43]; rfl
theorem t43x50 : (List.range' 43 7).all good = true := by decide +kernel
theorem t50x58 : (List.range' 50 8).all good = true := by decide +kernel
theorem t43x58 : (List.range' 43 15).all good = true := by
  change ((List.range' 43 7) ++ (List.range' 50 8)).all good = true
  rw [List.all_append,t43x50,t50x58]; rfl
theorem t29x58 : (List.range' 29 29).all good = true := by
  change ((List.range' 29 14) ++ (List.range' 43 15)).all good = true
  rw [List.all_append,t29x43,t43x58]; rfl
theorem t0x58 : (List.range' 0 58).all good = true := by
  change ((List.range' 0 29) ++ (List.range' 29 29)).all good = true
  rw [List.all_append,t0x29,t29x58]; rfl
theorem t58x65 : (List.range' 58 7).all good = true := by decide +kernel
theorem t65x72 : (List.range' 65 7).all good = true := by decide +kernel
theorem t58x72 : (List.range' 58 14).all good = true := by
  change ((List.range' 58 7) ++ (List.range' 65 7)).all good = true
  rw [List.all_append,t58x65,t65x72]; rfl
theorem t72x79 : (List.range' 72 7).all good = true := by decide +kernel
theorem t79x87 : (List.range' 79 8).all good = true := by decide +kernel
theorem t72x87 : (List.range' 72 15).all good = true := by
  change ((List.range' 72 7) ++ (List.range' 79 8)).all good = true
  rw [List.all_append,t72x79,t79x87]; rfl
theorem t58x87 : (List.range' 58 29).all good = true := by
  change ((List.range' 58 14) ++ (List.range' 72 15)).all good = true
  rw [List.all_append,t58x72,t72x87]; rfl
theorem t87x94 : (List.range' 87 7).all good = true := by decide +kernel
theorem t94x102 : (List.range' 94 8).all good = true := by decide +kernel
theorem t87x102 : (List.range' 87 15).all good = true := by
  change ((List.range' 87 7) ++ (List.range' 94 8)).all good = true
  rw [List.all_append,t87x94,t94x102]; rfl
theorem t102x109 : (List.range' 102 7).all good = true := by decide +kernel
theorem t109x117 : (List.range' 109 8).all good = true := by decide +kernel
theorem t102x117 : (List.range' 102 15).all good = true := by
  change ((List.range' 102 7) ++ (List.range' 109 8)).all good = true
  rw [List.all_append,t102x109,t109x117]; rfl
theorem t87x117 : (List.range' 87 30).all good = true := by
  change ((List.range' 87 15) ++ (List.range' 102 15)).all good = true
  rw [List.all_append,t87x102,t102x117]; rfl
theorem t58x117 : (List.range' 58 59).all good = true := by
  change ((List.range' 58 29) ++ (List.range' 87 30)).all good = true
  rw [List.all_append,t58x87,t87x117]; rfl
theorem t0x117 : (List.range' 0 117).all good = true := by
  change ((List.range' 0 58) ++ (List.range' 58 59)).all good = true
  rw [List.all_append,t0x58,t58x117]; rfl
theorem t117x124 : (List.range' 117 7).all good = true := by decide +kernel
theorem t124x131 : (List.range' 124 7).all good = true := by decide +kernel
theorem t117x131 : (List.range' 117 14).all good = true := by
  change ((List.range' 117 7) ++ (List.range' 124 7)).all good = true
  rw [List.all_append,t117x124,t124x131]; rfl
theorem t131x138 : (List.range' 131 7).all good = true := by decide +kernel
theorem t138x146 : (List.range' 138 8).all good = true := by decide +kernel
theorem t131x146 : (List.range' 131 15).all good = true := by
  change ((List.range' 131 7) ++ (List.range' 138 8)).all good = true
  rw [List.all_append,t131x138,t138x146]; rfl
theorem t117x146 : (List.range' 117 29).all good = true := by
  change ((List.range' 117 14) ++ (List.range' 131 15)).all good = true
  rw [List.all_append,t117x131,t131x146]; rfl
theorem t146x153 : (List.range' 146 7).all good = true := by decide +kernel
theorem t153x161 : (List.range' 153 8).all good = true := by decide +kernel
theorem t146x161 : (List.range' 146 15).all good = true := by
  change ((List.range' 146 7) ++ (List.range' 153 8)).all good = true
  rw [List.all_append,t146x153,t153x161]; rfl
theorem t161x168 : (List.range' 161 7).all good = true := by decide +kernel
theorem t168x176 : (List.range' 168 8).all good = true := by decide +kernel
theorem t161x176 : (List.range' 161 15).all good = true := by
  change ((List.range' 161 7) ++ (List.range' 168 8)).all good = true
  rw [List.all_append,t161x168,t168x176]; rfl
theorem t146x176 : (List.range' 146 30).all good = true := by
  change ((List.range' 146 15) ++ (List.range' 161 15)).all good = true
  rw [List.all_append,t146x161,t161x176]; rfl
theorem t117x176 : (List.range' 117 59).all good = true := by
  change ((List.range' 117 29) ++ (List.range' 146 30)).all good = true
  rw [List.all_append,t117x146,t146x176]; rfl
theorem t176x183 : (List.range' 176 7).all good = true := by decide +kernel
theorem t183x190 : (List.range' 183 7).all good = true := by decide +kernel
theorem t176x190 : (List.range' 176 14).all good = true := by
  change ((List.range' 176 7) ++ (List.range' 183 7)).all good = true
  rw [List.all_append,t176x183,t183x190]; rfl
theorem t190x197 : (List.range' 190 7).all good = true := by decide +kernel
theorem t197x205 : (List.range' 197 8).all good = true := by decide +kernel
theorem t190x205 : (List.range' 190 15).all good = true := by
  change ((List.range' 190 7) ++ (List.range' 197 8)).all good = true
  rw [List.all_append,t190x197,t197x205]; rfl
theorem t176x205 : (List.range' 176 29).all good = true := by
  change ((List.range' 176 14) ++ (List.range' 190 15)).all good = true
  rw [List.all_append,t176x190,t190x205]; rfl
theorem t205x212 : (List.range' 205 7).all good = true := by decide +kernel
theorem t212x220 : (List.range' 212 8).all good = true := by decide +kernel
theorem t205x220 : (List.range' 205 15).all good = true := by
  change ((List.range' 205 7) ++ (List.range' 212 8)).all good = true
  rw [List.all_append,t205x212,t212x220]; rfl
theorem t220x227 : (List.range' 220 7).all good = true := by decide +kernel
theorem t227x235 : (List.range' 227 8).all good = true := by decide +kernel
theorem t220x235 : (List.range' 220 15).all good = true := by
  change ((List.range' 220 7) ++ (List.range' 227 8)).all good = true
  rw [List.all_append,t220x227,t227x235]; rfl
theorem t205x235 : (List.range' 205 30).all good = true := by
  change ((List.range' 205 15) ++ (List.range' 220 15)).all good = true
  rw [List.all_append,t205x220,t220x235]; rfl
theorem t176x235 : (List.range' 176 59).all good = true := by
  change ((List.range' 176 29) ++ (List.range' 205 30)).all good = true
  rw [List.all_append,t176x205,t205x235]; rfl
theorem t117x235 : (List.range' 117 118).all good = true := by
  change ((List.range' 117 59) ++ (List.range' 176 59)).all good = true
  rw [List.all_append,t117x176,t176x235]; rfl
theorem t0x235 : (List.range' 0 235).all good = true := by
  change ((List.range' 0 117) ++ (List.range' 117 118)).all good = true
  rw [List.all_append,t0x117,t117x235]; rfl
theorem t235x242 : (List.range' 235 7).all good = true := by decide +kernel
theorem t242x249 : (List.range' 242 7).all good = true := by decide +kernel
theorem t235x249 : (List.range' 235 14).all good = true := by
  change ((List.range' 235 7) ++ (List.range' 242 7)).all good = true
  rw [List.all_append,t235x242,t242x249]; rfl
theorem t249x256 : (List.range' 249 7).all good = true := by decide +kernel
theorem t256x264 : (List.range' 256 8).all good = true := by decide +kernel
theorem t249x264 : (List.range' 249 15).all good = true := by
  change ((List.range' 249 7) ++ (List.range' 256 8)).all good = true
  rw [List.all_append,t249x256,t256x264]; rfl
theorem t235x264 : (List.range' 235 29).all good = true := by
  change ((List.range' 235 14) ++ (List.range' 249 15)).all good = true
  rw [List.all_append,t235x249,t249x264]; rfl
theorem t264x271 : (List.range' 264 7).all good = true := by decide +kernel
theorem t271x279 : (List.range' 271 8).all good = true := by decide +kernel
theorem t264x279 : (List.range' 264 15).all good = true := by
  change ((List.range' 264 7) ++ (List.range' 271 8)).all good = true
  rw [List.all_append,t264x271,t271x279]; rfl
theorem t279x286 : (List.range' 279 7).all good = true := by decide +kernel
theorem t286x294 : (List.range' 286 8).all good = true := by decide +kernel
theorem t279x294 : (List.range' 279 15).all good = true := by
  change ((List.range' 279 7) ++ (List.range' 286 8)).all good = true
  rw [List.all_append,t279x286,t286x294]; rfl
theorem t264x294 : (List.range' 264 30).all good = true := by
  change ((List.range' 264 15) ++ (List.range' 279 15)).all good = true
  rw [List.all_append,t264x279,t279x294]; rfl
theorem t235x294 : (List.range' 235 59).all good = true := by
  change ((List.range' 235 29) ++ (List.range' 264 30)).all good = true
  rw [List.all_append,t235x264,t264x294]; rfl
theorem t294x301 : (List.range' 294 7).all good = true := by decide +kernel
theorem t301x308 : (List.range' 301 7).all good = true := by decide +kernel
theorem t294x308 : (List.range' 294 14).all good = true := by
  change ((List.range' 294 7) ++ (List.range' 301 7)).all good = true
  rw [List.all_append,t294x301,t301x308]; rfl
theorem t308x315 : (List.range' 308 7).all good = true := by decide +kernel
theorem t315x323 : (List.range' 315 8).all good = true := by decide +kernel
theorem t308x323 : (List.range' 308 15).all good = true := by
  change ((List.range' 308 7) ++ (List.range' 315 8)).all good = true
  rw [List.all_append,t308x315,t315x323]; rfl
theorem t294x323 : (List.range' 294 29).all good = true := by
  change ((List.range' 294 14) ++ (List.range' 308 15)).all good = true
  rw [List.all_append,t294x308,t308x323]; rfl
theorem t323x330 : (List.range' 323 7).all good = true := by decide +kernel
theorem t330x338 : (List.range' 330 8).all good = true := by decide +kernel
theorem t323x338 : (List.range' 323 15).all good = true := by
  change ((List.range' 323 7) ++ (List.range' 330 8)).all good = true
  rw [List.all_append,t323x330,t330x338]; rfl
theorem t338x345 : (List.range' 338 7).all good = true := by decide +kernel
theorem t345x353 : (List.range' 345 8).all good = true := by decide +kernel
theorem t338x353 : (List.range' 338 15).all good = true := by
  change ((List.range' 338 7) ++ (List.range' 345 8)).all good = true
  rw [List.all_append,t338x345,t345x353]; rfl
theorem t323x353 : (List.range' 323 30).all good = true := by
  change ((List.range' 323 15) ++ (List.range' 338 15)).all good = true
  rw [List.all_append,t323x338,t338x353]; rfl
theorem t294x353 : (List.range' 294 59).all good = true := by
  change ((List.range' 294 29) ++ (List.range' 323 30)).all good = true
  rw [List.all_append,t294x323,t323x353]; rfl
theorem t235x353 : (List.range' 235 118).all good = true := by
  change ((List.range' 235 59) ++ (List.range' 294 59)).all good = true
  rw [List.all_append,t235x294,t294x353]; rfl
theorem t353x360 : (List.range' 353 7).all good = true := by decide +kernel
theorem t360x367 : (List.range' 360 7).all good = true := by decide +kernel
theorem t353x367 : (List.range' 353 14).all good = true := by
  change ((List.range' 353 7) ++ (List.range' 360 7)).all good = true
  rw [List.all_append,t353x360,t360x367]; rfl
theorem t367x374 : (List.range' 367 7).all good = true := by decide +kernel
theorem t374x382 : (List.range' 374 8).all good = true := by decide +kernel
theorem t367x382 : (List.range' 367 15).all good = true := by
  change ((List.range' 367 7) ++ (List.range' 374 8)).all good = true
  rw [List.all_append,t367x374,t374x382]; rfl
theorem t353x382 : (List.range' 353 29).all good = true := by
  change ((List.range' 353 14) ++ (List.range' 367 15)).all good = true
  rw [List.all_append,t353x367,t367x382]; rfl
theorem t382x389 : (List.range' 382 7).all good = true := by decide +kernel
theorem t389x397 : (List.range' 389 8).all good = true := by decide +kernel
theorem t382x397 : (List.range' 382 15).all good = true := by
  change ((List.range' 382 7) ++ (List.range' 389 8)).all good = true
  rw [List.all_append,t382x389,t389x397]; rfl
theorem t397x404 : (List.range' 397 7).all good = true := by decide +kernel
theorem t404x412 : (List.range' 404 8).all good = true := by decide +kernel
theorem t397x412 : (List.range' 397 15).all good = true := by
  change ((List.range' 397 7) ++ (List.range' 404 8)).all good = true
  rw [List.all_append,t397x404,t404x412]; rfl
theorem t382x412 : (List.range' 382 30).all good = true := by
  change ((List.range' 382 15) ++ (List.range' 397 15)).all good = true
  rw [List.all_append,t382x397,t397x412]; rfl
theorem t353x412 : (List.range' 353 59).all good = true := by
  change ((List.range' 353 29) ++ (List.range' 382 30)).all good = true
  rw [List.all_append,t353x382,t382x412]; rfl
theorem t412x419 : (List.range' 412 7).all good = true := by decide +kernel
theorem t419x426 : (List.range' 419 7).all good = true := by decide +kernel
theorem t412x426 : (List.range' 412 14).all good = true := by
  change ((List.range' 412 7) ++ (List.range' 419 7)).all good = true
  rw [List.all_append,t412x419,t419x426]; rfl
theorem t426x433 : (List.range' 426 7).all good = true := by decide +kernel
theorem t433x441 : (List.range' 433 8).all good = true := by decide +kernel
theorem t426x441 : (List.range' 426 15).all good = true := by
  change ((List.range' 426 7) ++ (List.range' 433 8)).all good = true
  rw [List.all_append,t426x433,t433x441]; rfl
theorem t412x441 : (List.range' 412 29).all good = true := by
  change ((List.range' 412 14) ++ (List.range' 426 15)).all good = true
  rw [List.all_append,t412x426,t426x441]; rfl
theorem t441x448 : (List.range' 441 7).all good = true := by decide +kernel
theorem t448x456 : (List.range' 448 8).all good = true := by decide +kernel
theorem t441x456 : (List.range' 441 15).all good = true := by
  change ((List.range' 441 7) ++ (List.range' 448 8)).all good = true
  rw [List.all_append,t441x448,t448x456]; rfl
theorem t456x463 : (List.range' 456 7).all good = true := by decide +kernel
theorem t463x471 : (List.range' 463 8).all good = true := by decide +kernel
theorem t456x471 : (List.range' 456 15).all good = true := by
  change ((List.range' 456 7) ++ (List.range' 463 8)).all good = true
  rw [List.all_append,t456x463,t463x471]; rfl
theorem t441x471 : (List.range' 441 30).all good = true := by
  change ((List.range' 441 15) ++ (List.range' 456 15)).all good = true
  rw [List.all_append,t441x456,t456x471]; rfl
theorem t412x471 : (List.range' 412 59).all good = true := by
  change ((List.range' 412 29) ++ (List.range' 441 30)).all good = true
  rw [List.all_append,t412x441,t441x471]; rfl
theorem t353x471 : (List.range' 353 118).all good = true := by
  change ((List.range' 353 59) ++ (List.range' 412 59)).all good = true
  rw [List.all_append,t353x412,t412x471]; rfl
theorem t235x471 : (List.range' 235 236).all good = true := by
  change ((List.range' 235 118) ++ (List.range' 353 118)).all good = true
  rw [List.all_append,t235x353,t353x471]; rfl
theorem t0x471 : (List.range' 0 471).all good = true := by
  change ((List.range' 0 235) ++ (List.range' 235 236)).all good = true
  rw [List.all_append,t0x235,t235x471]; rfl
theorem rows : (List.range 471).all good = true := t0x471
#print axioms rows
end P278.Bridge
