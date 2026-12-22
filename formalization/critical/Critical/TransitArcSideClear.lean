import Critical.TransitArcReplayNormalize

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcSideClearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcSideClearSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

theorem side_zero {j : Fin p.n}
    (hj : D*w/2+w < dist (p.center i) (p.center j))
    {f : E₀} (hf : Inside f (p.center i) (D*w/2)) :
    slice p j f = 0 := by
  apply Lp.ext
  filter_upwards [slice_ae p j f,hf,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)]
    with x hx hf' h₀
  rw [hx,h₀]
  by_cases hx' : x ∈ p.label ⁻¹' ({j} : Set (Fin p.n))
  · rw [indicator_of_mem hx']
    apply hf'
    intro hh
    have hu : dist x (p.center i) ≤ D*w/2 := hh
    rw [dist_comm] at hu
    exact not_le_of_gt hj ((dist_triangle _ x _).trans (add_le_add hu (site_radius p j hx')))
  exact indicator_of_not_mem hx' _

theorem side_clear (hw : 0 < w) (hd : 0 ≤ D) {Live : Fin p.n → Prop}
    (hf : ∀ j ∈ neighborhood p i (D+6), ¬ Live j)
    (hg : ∀ j, (∀ l ∈ neighborhood p j 4, ¬ Live l) →
      ∀ f, Inside f (p.center j) w → (T-S) f = 0) :
    LocalMatch S T (p.center i) (D*w/2) := by
  intro f h
  have he (j : Fin p.n) : (T-S) (slice p j f) = 0 := by
    rcases lt_or_ge (D*w/2+w) (dist (p.center i) (p.center j)) with hj|hj
    · rw [side_zero hj h,map_zero]
    refine hg j ?_ _ (slice_inside _ _ _)
    intro l hl
    have hh := (Finset.mem_filter.mp hl).2
    refine hf l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
    exact (dist_triangle _ (p.center j) _).trans_lt (by
      linarith only [hj,hh,mul_nonneg hd hw.le,hw])
  have hz : (T-S) f = 0 := by
    calc
      _ = (T-S) (∑ j, slice p j f) := by rw [slice_sum]
      _ = 0 := by rw [map_sum]; exact Finset.sum_eq_zero (fun j _ => he j)
  rw [ContinuousLinearMap.sub_apply] at hz
  exact (sub_eq_zero.mp hz).symm

end Critical.LinearFlow.Meter
