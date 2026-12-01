module

public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.CertConstants.Gamma
public import Mathlib.Tactic.IntervalCases

/-!
# Rational enclosures of `2^(k/16)` and `3^(k/16)`

Tables `pow2Lo`, `pow2Hi`, `pow3Lo`, `pow3Hi` of rational bounds for `2^(k/16)` and `3^(k/16)`,
`k < 16`, each checked by comparing sixteenth powers, and the glue
`d ^ (m + k/16) = d ^ m * d ^ (k/16)` for `d > 0` and `m ∈ ℤ`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open Real

namespace RiemannMasullo

namespace CertConstants

/-- Lower bounds for `2^(k/16)`, `k < 16` (`1` for `k ≥ 16`). -/
def pow2Lo : ℕ → ℚ
  | 0 => 1
  | 1 => 1.0442737824274138
  | 2 => 1.0905077326652576
  | 3 => 1.1387886347566916
  | 4 => 1.189207115002721
  | 5 => 1.241857812073484
  | 6 => 1.2968395546510096
  | 7 => 1.3542555469368927
  | 8 => 1.414213562373095
  | 9 => 1.4768261459394993
  | 10 => 1.5422108254079408
  | 11 => 1.6104903319492543
  | 12 => 1.681792830507429
  | 13 => 1.7562521603732994
  | 14 => 1.8340080864093424
  | 15 => 1.9152065613971472
  | _ => 1

/-- Upper bounds for `2^(k/16)`, `k < 16` (`1` for `k ≥ 16`). -/
def pow2Hi : ℕ → ℚ
  | 0 => 1
  | 1 => 1.0442737824274139
  | 2 => 1.0905077326652577
  | 3 => 1.1387886347566917
  | 4 => 1.1892071150027211
  | 5 => 1.2418578120734841
  | 6 => 1.2968395546510097
  | 7 => 1.3542555469368928
  | 8 => 1.4142135623730951
  | 9 => 1.4768261459394994
  | 10 => 1.5422108254079409
  | 11 => 1.6104903319492544
  | 12 => 1.6817928305074291
  | 13 => 1.7562521603732995
  | 14 => 1.8340080864093425
  | 15 => 1.9152065613971473
  | _ => 1

/-- Lower bounds for `3^(k/16)`, `k < 16` (`1` for `k ≥ 16`). -/
def pow3Lo : ℕ → ℚ
  | 0 => 1
  | 1 => 1.0710754830729144
  | 2 => 1.147202690439877
  | 3 => 1.2287406758454385
  | 4 => 1.3160740129524924
  | 5 => 1.4096146091827999
  | 6 => 1.5098036484771049
  | 7 => 1.6171136721378639
  | 8 => 1.7320508075688772
  | 9 => 1.8551571554236668
  | 10 => 1.9870133464215778
  | 11 => 2.1282412798908198
  | 12 => 2.2795070569547776
  | 13 => 2.441524122195956
  | 14 => 2.615056628615207
  | 15 => 2.8009230417570599
  | _ => 1

/-- Upper bounds for `3^(k/16)`, `k < 16` (`1` for `k ≥ 16`). -/
def pow3Hi : ℕ → ℚ
  | 0 => 1
  | 1 => 1.0710754830729145
  | 2 => 1.1472026904398771
  | 3 => 1.2287406758454386
  | 4 => 1.3160740129524925
  | 5 => 1.4096146091828
  | 6 => 1.509803648477105
  | 7 => 1.617113672137864
  | 8 => 1.7320508075688773
  | 9 => 1.8551571554236669
  | 10 => 1.9870133464215779
  | 11 => 2.1282412798908199
  | 12 => 2.2795070569547777
  | 13 => 2.4415241221959561
  | 14 => 2.6150566286152071
  | 15 => 2.80092304175706
  | _ => 1

/-- For `a ≥ 0`, `a ^ (k / 16) = (a ^ k) ^ (1 / 16)`. -/
theorem rpow_div_sixteen_eq (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    a ^ ((k : ℝ) / 16) = (a ^ k) ^ ((1 : ℝ) / ((16 : ℕ) : ℝ)) := by
  rw [← rpow_natCast, ← rpow_mul ha]
  congr 1
  push_cast
  ring

/-- An enclosure of `a ^ (k / 16)` from rationals `lo, hi ≥ 0` with `lo ^ 16 ≤ a ^ k ≤ hi ^ 16`. -/
theorem rpow_div_sixteen_encl_of_pow (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (lo hi : ℚ) (hlo : 0 ≤ lo)
    (hhi : 0 ≤ hi) (h1 : (lo : ℝ) ^ 16 ≤ a ^ k) (h2 : a ^ k ≤ (hi : ℝ) ^ 16) :
    Encl (a ^ ((k : ℝ) / 16)) lo hi := by
  rw [rpow_div_sixteen_eq a ha k]
  exact ⟨le_rpow_one_div_of_pow_le (by norm_num) (by exact_mod_cast hlo) h1,
    rpow_one_div_le_of_le_pow (by norm_num) (by positivity) (by exact_mod_cast hhi) h2⟩

/-- `2^(k/16) ∈ [pow2Lo k, pow2Hi k]` for `k < 16`. -/
theorem two_rpow_div_sixteen_encl (k : ℕ) (hk : k < 16) :
    Encl ((2 : ℝ) ^ ((k : ℝ) / 16)) (pow2Lo k) (pow2Hi k) := by
  refine rpow_div_sixteen_encl_of_pow 2 (by norm_num) k _ _ ?_ ?_ ?_ ?_ <;>
  interval_cases k <;> norm_num [pow2Lo, pow2Hi]

/-- `3^(k/16) ∈ [pow3Lo k, pow3Hi k]` for `k < 16`. -/
theorem three_rpow_div_sixteen_encl (k : ℕ) (hk : k < 16) :
    Encl ((3 : ℝ) ^ ((k : ℝ) / 16)) (pow3Lo k) (pow3Hi k) := by
  refine rpow_div_sixteen_encl_of_pow 3 (by norm_num) k _ _ ?_ ?_ ?_ ?_ <;>
  interval_cases k <;> norm_num [pow3Lo, pow3Hi]

/-- `d ^ (m + k/16) = d ^ m * d ^ (k/16)` for `d > 0`, `m ∈ ℤ`. -/
theorem rpow_int_add_div_sixteen (d : ℝ) (hd : 0 < d) (m : ℤ) (k : ℕ) :
    d ^ ((m : ℝ) + (k : ℝ) / 16) = d ^ m * d ^ ((k : ℝ) / 16) := by
  rw [rpow_add hd, rpow_intCast]

/-- `d ^ q = d ^ m * d ^ (k/16)` for `d > 0` and `q = m + k/16` with `m ∈ ℤ`. -/
theorem rpow_eq_zpow_mul_rpow_div_sixteen (d : ℝ) (hd : 0 < d) (q : ℝ) (m : ℤ) (k : ℕ)
    (hq : q = m + (k : ℝ) / 16) : d ^ q = d ^ m * d ^ ((k : ℝ) / 16) := by
  rw [hq, rpow_int_add_div_sixteen d hd m k]

end CertConstants

end RiemannMasullo
