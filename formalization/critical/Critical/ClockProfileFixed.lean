import Critical.ClockProfileSpread

/-! The price of a fixed kinetic probe is of order five after spatial integration. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


variable {κ A R H : ℝ} {Y : Ends (Fin 1) → ℂ}

theorem tiny_fifth (hN : 0 < N) : tiny N^2560 = 1/N^5 := by
  rw [show (2560:ℕ) = 512*5 from rfl,pow_mul,tiny_512 hN,one_div,inv_pow]

theorem fixed_cost (ha : 0 ≤ A) (hh : 0 ≤ H) (hκ : 0 < κ) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} {Y : Ends (Fin 1) → ℂ},
      radiusTime x ≤ 1 → Spread κ (Real.exp x) A Y →
      Height x (H*tiny N^3072) Y →
      (∫ z, ‖weighted x k Y z‖) ≤ 1/N^5 := by
  obtain ⟨J,hj⟩ := spatial_cost (by positivity : 0 < κ/769/2/64/16)
  have hJ := hj.bound
  let c := fixedCharge (κ/769) k * (H+A) * (1+J)^7
  filter_upwards [tiny_margins c,eventually_ge_atTop (1:ℝ)] with N hp hn
  intro x Y hw h h₀
  have hn' := zero_lt_one.trans_le hn
  have ht := tiny_pos hn'
  have hu := tiny_small hn
  have he := h.refine_bound (by positivity : 0 < tiny N^4) h₀
  have hs := charged k hw (by positivity) (by positivity) he hj
  rw [← pow_mul] at hs
  have h₁ : (tiny N^4)⁻¹*(H*tiny N^3072) ≤ H*tiny N^(2560+1) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ H*tiny N^((2560+1)+4) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le hu (by decide)) hh
      _ = _ := by rw [pow_add]; ring
  have h₂ : tiny N^(4*768)*A ≤ A*tiny N^(2560+1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le hu (by decide)) ha
  have hc : 0 ≤ fixedCharge (κ/769) k := by
    have := allowance_nonneg k
    unfold fixedCharge
    positivity
  refine hs.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc) (by positivity)).trans ?_)
  rw [pow_succ,← tiny_fifth hn']
  unfold c at hp
  linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le 2560),pow_nonneg ht.le 2560]

open Return.Difference

theorem finite_cost (ha : 0 ≤ A) (hh : 0 ≤ H) (hκ : 0 < κ) :
    ∀ᶠ N in atTop, ∀ i j : Fin 4, ∀ {x : ℝ} {Y : Ends (Fin 1) → ℂ},
      radiusTime x ≤ 1 → Spread κ (Real.exp x) A Y →
      Height x (H*tiny N^3072) Y →
      (∫ z, ‖weighted x (direction i j) Y z‖) ≤ 1/N^5 :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => fixed_cost (direction i j) ha hh hκ

end Projection

end Critical.TwoLoop.Physical
