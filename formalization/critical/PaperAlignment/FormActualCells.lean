import PaperAlignment.FormActualPrice
import PaperAlignment.FormFrame

/-! Finitely many active cells on every fixed observation ball, including the latest actual change. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance actualCellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Removal

open Classical OffBall.Source.Rows

variable {g : Frame Ω m} {x D M : ℝ} {u : ℕ → Ω}

def Covered (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (g : Frame Ω m) (x : ℝ) (u : ℕ → Ω) (D : ℝ) (d : ℕ) (M : ℝ) : Prop :=
  ∃ (hr : Regular g.a) (V : Finset (Fin (g.a.r.tiles (g.j-d)).n)), (V.card:ℝ) ≤ D ∧
    ∀ y : UnitTorus, dist g.center y ≤ M * Real.exp x →
      let n : ℝ := ⌊g.a.i.length⌋₊
      let hn : 0 < n := by unfold n; exact_mod_cast Nat.floor_pos.mpr hr.large.le
      let paint := (m.rule W g.a.r g.a.a n).paint g.a.r hn (g.a.pre 0)
      paint.m (g.j-d) (restore W u) y ≠ 0 →
        (g.a.r.tiles (g.j-d)).label y ∈ V

theorem cover (ho : g.a.Origin W φ (L+1) B) (hs : priorSafe g.a P (g.j+1))
    (hx : x ∈ g.a.r.arc (g.j+1)) (h : u ∉ overflow W φ L B g D)
    (d : ℕ) (hm : 1 ≤ M) (hl : 2*M*Real.exp (d:ℝ)+1 < g.a.i.length) :
    Covered W g x u D d M := by
  let v := g.visit ho hs
  let i := g.j-d
  let V := v.lit W ho.regular 1 i (restore W u)
  have hc : (V.card:ℝ) ≤ D := le_of_not_gt fun hh =>
    h ⟨ho,hs,⟨i,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩,hh⟩
  refine ⟨ho.regular,V,hc,?_⟩
  intro y hy n hn p hp
  have hw := Rows.width_pos v d
  have ht : v.radius ≤ Real.exp (d:ℝ)*Rows.width v d := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Visit.radius,Real.sq_sqrt (show 0 ≤ v.time from (v.p.r.pos _).le),mul_pow,Rows.width,
      Real.sq_sqrt (v.stamp_pos d).le,← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    exact stamp_bound v d
  have hu : Real.exp x ≤ 2*v.radius :=
    (div_le_iff₀ v.radius_pos).mp (ArcRead.ratio (a := g.a) g.inside hx).2
  have hz : dist g.center ((g.a.r.tiles i).center ((g.a.r.tiles i).label y)) <
      g.a.i.length*Rows.width v d := by
    have hr : dist y ((g.a.r.tiles i).center ((g.a.r.tiles i).label y)) ≤ Rows.width v d :=
      (g.a.r.tiles i).near y
    refine (dist_triangle g.center y _).trans_lt ?_
    have he := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left ht
      (by norm_num : (0:ℝ) ≤ 2))) (zero_le_one.trans hm)
    linarith only [mul_lt_mul_of_pos_right hl hw,hy,hr,he]
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · rw [Metric.mem_ball,pow_one]
    exact hz
  · exact ((v.paint W ho.regular).active_iff v.p.r _ _ (restore W u)).mpr ⟨y,rfl,hp⟩

end Removal
end Critical.Shield.Alarm.Selection
