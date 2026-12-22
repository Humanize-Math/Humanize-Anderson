import Critical.BornCell

/-! The local probability cost of one mask is independent of the
size of the cover. In particular no spatial union over the torus occurs. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornRareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
namespace Density
local notation "ν" => (volume : Measure UnitTorus)
variable {W} {D : UnitTorus → Ω → ℝ} {T : Ω → UnitTorusOperator} {B : ℝ}

open Shield.Alarm Shield.Alarm.Mass Set
variable {w R : ℝ} (b : Seed.Cover w) (F : Fin b.n → Set Ω)

def touched (j : Fin b.n) : Set Ω := ⋃ k ∈ neighborhood b j 4, F k

theorem cell_small (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ R)
    (hf : ∀ j, MeasurableSet (F j)) (he : ∀ j, (P : Measure Ω).real (F j) ≤ R) (B : ℝ) :
    Small P (cellWeight b (touched b F) B) (B^2*81*Real.sqrt R) := by
  let G := touched b F
  have hm (j) : MeasurableSet (G j) := MeasurableSet.biUnion
    (Set.to_countable _) (fun k _ => hf k)
  have hc (x) : Measurable (cellWeight b G B x) :=
    measurable_const.indicator (hm _)
  have hn (x z) : 0 ≤ cellWeight b G B x z :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hb (x z) : |cellWeight b G B x z| ≤ B^2 := by
    rw [abs_of_nonneg (hn _ _),cellWeight]
    by_cases h : z ∈ G (b.label x)
    · rw [indicator_of_mem h]
    · rw [indicator_of_not_mem h]; exact sq_nonneg _
  refine ⟨by positivity,?_,hn,?_,?_⟩
  · let S : Set (UnitTorus × Ω) := {u | u.2 ∈ G (b.label u.1)}
    have hs : S = ⋃ j, (site b j) ×ˢ G j := by
      ext u
      simp [S,site]
    change Measurable (S.indicator (fun _ => B^2))
    rw [hs]
    exact measurable_const.indicator (MeasurableSet.iUnion
      (fun j => (site_meas b j).prod (hm j)))
  · intro x
    have hl : MemLp (cellWeight b G B x) 2 μ :=
      MemLp.of_bound (hc x).aestronglyMeasurable (B^2)
        (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb x z)
    exact hl.integrable_sq
  · intro x
    refine (rare_charge b (b.label x) hw hu (show (0:ℝ) < 4 by norm_num) hr F hf he
      _ (hc x) (hb x) ?_).trans_eq ?_
    · intro z hz
      exact indicator_of_not_mem (show z ∉ G (b.label x) by simpa [G,touched] using hz) _
    · rw [mul_pow _ (Real.sqrt R),Real.sq_sqrt hr]
      ring

end Density
end Critical.Trajectory.FirstContact.Outer
