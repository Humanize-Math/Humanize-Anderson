import Critical.ClockProfileNear

/-! The leading one-point estimate gives a bound of order three quarters for all finite differences. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 260000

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

variable {g : ℝ}

theorem first_power (ha : 1 ≤ a) (hg : 0 ≤ g) (hu : g ≤ 8/a^8) :
    g^(63/32:ℝ) ≤ 64/a^15 := by
  have hp := zero_lt_one.trans_le ha
  have h₀ : (8:ℝ)^(63/32:ℝ) ≤ 64 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
      (by norm_num : (63:ℝ)/32 ≤ 2)).trans_eq (by norm_num)
  have h₁ : a^15 ≤ (a^8)^(63/32:ℝ) := by
    rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  refine (Real.rpow_le_rpow hg hu (by norm_num : (0:ℝ) ≤ 63/32)).trans ?_
  rw [Real.div_rpow (by norm_num) (by positivity)]
  gcongr

theorem interpolate (ha : 1 ≤ a) (hA : 0 ≤ A) (hH : 0 ≤ H) (hu : 64*A + H ≤ a)
    (h : R ≤ 64/a^15) :
    A*a^2*R + H/a^16 ≤ 1/a^12 := by
  have hp := zero_lt_one.trans_le ha
  calc
    _ ≤ A*a^2*(64/a^15) + H/a^13 := by
      gcongr <;> first | assumption | norm_num
    _ = (64*A + H)/a^13 := by field_simp; ring
    _ ≤ a/a^13 := by gcongr
    _ = _ := by field_simp; ring

theorem mode_estimate (hA : 0 ≤ A) (hk : 0 < κ) :
    ∀ᶠ a in atTop, ∀ {x g : ℝ} {Y : Ends (Fin 1) → ℂ},
      radiusTime x ≤ 1 → 0 ≤ g → g ≤ 8/a^8 → Continuous Y →
      Spread κ (Real.exp x) A Y →
      radiusTime x*(∫ z, ‖Y z‖) ≤ g^(63/32:ℝ) →
      (∫ z, ‖weighted x k Y z‖) ≤ 1/a^12 := by
  obtain ⟨H,hH⟩ := spatial_cost (by positivity : 0 < κ/2/2/64/16)
  have he := hH.bound
  let c := allowance k*(1+(32/κ)^2)
  let d := fixedCharge (κ/2) k*A*(1+H)^7
  have hc := allowance_nonneg k
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (64*c+d)] with a ha hu
  intro x g Y hw hg hg' hy h h₀
  refine (projection_integral k hw hk ha hA h hH hy).trans ?_
  have h₁ := interpolate ha (show 0 ≤ c by unfold c; positivity)
    (show 0 ≤ d by unfold d fixedCharge; positivity) hu (h₀.trans (first_power ha hg hg'))
  refine le_trans (le_of_eq ?_) h₁
  unfold c d radiusTime
  ring

open Return.Difference

theorem all_probes (hA : 0 ≤ A) (hk : 0 < κ) :
    ∀ᶠ a in atTop, ∀ i j : Fin 4, ∀ {x g : ℝ} {Y : Ends (Fin 1) → ℂ},
      radiusTime x ≤ 1 → 0 ≤ g → g ≤ 8/a^8 → Continuous Y →
      Spread κ (Real.exp x) A Y →
      radiusTime x*(∫ z, ‖Y z‖) ≤ g^(63/32:ℝ) →
      (∫ z, ‖weighted x (direction i j) Y z‖) ≤ 1/a^12 :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => mode_estimate (direction i j) hA hk

end Projection

end Critical.TwoLoop.Physical
