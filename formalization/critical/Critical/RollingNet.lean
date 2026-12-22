import Critical.RollingVersion
import FixedMass.DistributionLaw

/-! A common five dimensional net for the scale and the torus. -/
noncomputable section
namespace Critical.Shield.RollingNoise
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

private abbrev NoiseGrid (n : ℕ) := Fin 4 → Fin (4 ^ n)

private def noiseGridPoint (L : ℝ) (n : ℕ) (j : NoiseGrid n) : PAMTorus L :=
  torusProjection4 L fun i ↦ (L / (4 : ℝ) ^ n) * (j i : ℕ)

private theorem noiseGridPoint_cover (L : ℝ) [hL : Fact (0 < L)] (n : ℕ) (x : PAMTorus L) :
    ∃ k : NoiseGrid n, dist x (noiseGridPoint L n k) < (2 * L) * ((1 : ℝ) / 4) ^ n := by
  let u := torusRepresentative4 L x
  let r := L / (4 : ℝ) ^ n
  have hL₀ : 0 < L := hL.out
  have hr : 0 < r := by dsimp [r]; positivity
  have hu (j : Fin 4) : u j ∈ Ico (0 : ℝ) L := by
    simpa only [u, torusRepresentative4, zero_add] using (AddCircle.measurableEquivIco L 0 (x j)).2
  have hr4 : r * (4 : ℝ) ^ n = L := by dsimp [r]; field_simp
  have hratio (j : Fin 4) : u j / r < (4 : ℝ) ^ n :=
    (div_lt_iff₀ hr).mpr (by rw [mul_comm, hr4]; exact (hu j).2)
  let k (j : Fin 4) : Fin (4 ^ n) := ⟨⌊u j / r⌋₊,
    Nat.floor_lt (div_nonneg (hu j).1 hr.le) |>.mpr (by exact_mod_cast hratio j)⟩
  let v : Coordinates 4 := fun j ↦ r * (k j : ℕ)
  have hUV (j : Fin 4) : |u j - v j| ≤ r := by
    have hLo := Nat.floor_le (div_nonneg (hu j).1 hr.le)
    have hHi := Nat.lt_floor_add_one (u j / r)
    have hlo := (le_div_iff₀ hr).mp hLo
    have hhi := (div_lt_iff₀ hr).mp hHi
    rw [abs_of_nonneg (show 0 ≤ u j - v j by
      change 0 ≤ u j - r * (⌊u j / r⌋₊ : ℝ)
      linarith only [hlo, show (⌊u j / r⌋₊ : ℝ) * r = r * (⌊u j / r⌋₊ : ℝ) by ring])]
    change u j - r * (⌊u j / r⌋₊ : ℝ) ≤ r
    linarith only [hhi, show ((⌊u j / r⌋₊ : ℝ) + 1) * r = r * (⌊u j / r⌋₊ : ℝ) + r by ring]
  have hNorm : ‖torusProjection4 L (u - v)‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun j ↦ ?_
    exact (show ‖torusProjection4 L (u - v) j‖ ≤ ‖(u - v) j‖ from
      QuotientAddGroup.norm_mk_le_norm).trans (hUV j)
  refine ⟨k, ?_⟩
  have hx : torusProjection4 L u = x := torusProjection4_representative L x
  change dist x (torusProjection4 L v) < _
  rw [dist_eq_norm, ← hx, ← torusProjection4_sub]
  refine hNorm.trans_lt ?_
  have hEq : (2 * L) * ((1 : ℝ) / 4) ^ n = 2 * r := by
    dsimp [r]
    rw [one_div, inv_pow, ← div_eq_mul_inv, mul_div_assoc]
  rw [hEq]
  linarith

private theorem noiseGrid_card (n : ℕ) : Fintype.card (NoiseGrid n) ≤ 256 ^ n := by
  change Fintype.card (Fin 4 → Fin (4 ^ n)) ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.pow_mul, mul_comm n 4,
    Nat.pow_mul]



abbrev Range (a : ℝ) := Icc a (1:ℝ)
abbrev Domain (a : ℝ) := Range a × UnitTorus

variable {a : ℝ}

private def mark (ha : a ≤ 1) (n : ℕ) (i : Fin (4^n)) : Range a :=
  ⟨max a ((i:ℝ)/(4:ℝ)^n),le_max_left _ _,max_le ha (by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast i.isLt.le)⟩

private theorem scale_net (hp : 0 < a) (ha : a ≤ 1) (n : ℕ) (x : Range a) :
    ∃ k, dist x (mark ha n k) < 2 * ((1:ℝ)/4)^n := by
  have hx : 0 ≤ (x:ℝ) := hp.le.trans x.property.1
  have h₁ := x.property.2
  have ht : 1 ≤ (4:ℝ)^n := one_le_pow₀ (by norm_num)
  let r := ((4:ℝ)^n-1)*(x:ℝ)
  have hr : 0 ≤ r := mul_nonneg (sub_nonneg.mpr ht) hx
  have hu : r < (4:ℝ)^n :=
    (mul_le_of_le_one_right (sub_nonneg.mpr ht) h₁).trans_lt (by linarith)
  let i : Fin (4^n) := ⟨⌊r⌋₊, (Nat.floor_lt hr).mpr (by exact_mod_cast hu)⟩
  have hl : (i:ℝ) ≤ r := Nat.floor_le hr
  have hh : r < (i:ℝ) + 1 := Nat.lt_floor_add_one _
  have hw : ((i:ℝ)/(4:ℝ)^n) ≤ x := by
    rw [div_le_iff₀ (by positivity)]
    unfold r at hl
    linarith
  refine ⟨i,?_⟩
  change dist (x:ℝ) (max a ((i:ℝ)/(4:ℝ)^n)) < _
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (max_le x.property.1 hw))]
  refine (sub_le_sub_left (le_max_right _ _) _).trans_lt ?_
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  unfold r at hh
  linarith

def point (ha : a ≤ 1) (n : ℕ) (j : Fin (4^n) × (Fin 4 → Fin (4^n))) : Domain a :=
  (mark ha n j.1, noiseGridPoint 1 n j.2)

theorem cover (hp : 0 < a) (ha : a ≤ 1) (n : ℕ) (x : Domain a) :
    ∃ j, dist x (point ha n j) < 2 * ((1:ℝ)/4)^n := by
  obtain ⟨i,hi⟩ := scale_net hp ha n x.1
  obtain ⟨j,hj⟩ := noiseGridPoint_cover 1 n x.2
  rw [mul_one] at hj
  exact ⟨(i,j),max_lt hi hj⟩

theorem card (n : ℕ) :
    Fintype.card (Fin (4^n) × (Fin 4 → Fin (4^n))) ≤ 1024^n := by
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (noiseGrid_card n)).trans_eq (mul_pow 4 256 n).symm

end Critical.Shield.RollingNoise
