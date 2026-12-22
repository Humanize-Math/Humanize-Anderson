import PaperAlignment.FormCentreWindows

/-! Lift the actual nonzero correction to Euclidean observation coordinates. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance centreCoordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)}

namespace Centres

open Classical OffBall.Source.Rows

open Removal
variable {g : Frame Ω m} {x D M : ℝ} {u : ℕ → Ω}

def active (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (g : Frame Ω m) (x : ℝ) (u : ℕ → Ω) (d : ℕ) : Set (Coordinates 4) :=
  {z | ∃ hr : Regular g.a,
    let n : ℝ := ⌊g.a.i.length⌋₊
    let hn : 0 < n := by unfold n; exact_mod_cast Nat.floor_pos.mpr hr.large.le
    let paint := (m.rule W g.a.r g.a.a n).paint g.a.r hn (g.a.pre 0)
    paint.m (g.j-d) (restore W u) (rareRoughCellProjection (Real.exp x) g.center z) ≠ 0}

def scale (g : Frame Ω m) (x : ℝ) (d : ℕ) :=
  Real.sqrt (g.a.r.t (g.j-d+1)) / Real.exp x

theorem finite_image {I : Type} (V : Finset I) (hV : (V.card:ℝ) ≤ D) (y : I → Coordinates 4) :
    ∃ p : Fin ⌈D⌉₊ → Coordinates 4, ∀ i ∈ V, ∃ l, p l = y i := by
  have hc : V.card ≤ ⌈D⌉₊ := Nat.cast_le.mp (hV.trans (Nat.le_ceil D))
  let p (l : Fin ⌈D⌉₊) := if h : l.val < V.card then y (V.equivFin.symm ⟨l.val,h⟩).val else 0
  refine ⟨p,?_⟩
  intro i hi
  let l := V.equivFin ⟨i,hi⟩
  refine ⟨Fin.castLE hc l,?_⟩
  change (if h : l.val < V.card then y (V.equivFin.symm ⟨l.val,h⟩).val else 0) = y i
  rw [dif_pos l.isLt]
  exact congrArg (fun z : ↥V => y z.val) (V.equivFin.symm_apply_apply ⟨i,hi⟩)

theorem covered {d : ℕ} (h : Covered W g x u D d M)
    (ht : Real.exp x * (M+scale g x d) < 1/2) :
    ∃ p : Fin ⌈D⌉₊ → Coordinates 4, Covers (active W g x u d) (scale g x d) M p := by
  obtain ⟨hr,V,hV,hv⟩ := h
  let r := Real.exp x
  have hp : 0 < r := Real.exp_pos x
  let c := g.a.r.tiles (g.j-d)
  let Y (i : Fin c.n) := rareCandidateLift r (c.center i - g.center)
  obtain ⟨p,hp'⟩ := finite_image V hV Y
  refine ⟨p,?_⟩
  rintro z ⟨_,hz⟩ hm
  let y := rareRoughCellProjection r g.center z
  have he : rareRoughCellProjection r g.center 0 = g.center := by
    rw [rareRoughCellProjection,smul_zero,
      show torusProjection4 1 0 = 0 by ext i; simp [torusProjection4],add_zero]
  have hy : dist g.center y ≤ M*r := by
    have hh := dist_rareRoughCellProjection_le hp.le g.center 0 z
    rw [he,dist_zero_left,mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hm hp.le)
  obtain ⟨i,hi⟩ := hp' _ (hv y hy hz)
  refine ⟨i,?_⟩
  rw [hi]
  apply (rareRoughCellProjection_dist_le_iff hp g.center (c.center (c.label y)) z
    ((mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) hp.le).trans_lt ht)).mp
  rw [scale,mul_div_cancel₀ _ (Real.exp_pos _).ne']
  exact c.near y

end Centres
end Critical.Shield.Alarm.Selection
