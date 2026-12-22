import PaperAlignment.ShapeScoreFinal
import PaperAlignment.ShapeScorePlan
import Critical.ScoreHeatSeed
import Critical.SpatialRestartActive
import PaperAlignment.ShapeJumpWindow

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segWidthSelection : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}



open PointCut.Look (OnSegment)
open TwoLoop.Return.FinitePart (segment)
variable {χ : ℕ → UnitTorusMollifier} {ψ : UnitTorusMollifier} {κ : ℝ}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True)}

theorem SegmentScreens.weaken {a b : ℝ} (h : SegmentScreens W φ ψ m L B a) (hu : b ≤ a) :
    SegmentScreens W φ ψ m L B b := by
  intro J κ
  filter_upwards [h J κ] with N hn t ht v hv hp
  exact (hn ht v hv hp).trans (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hu v.p.i.length_pos.le)))

theorem segment_replace_wide {φ ψ : UnitTorusMollifier} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (Y : ℝ) (hT : TalentiSharpSobolev4) (hB : 0 < B) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : m.H ≤ 104) (hr : m.ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (2+1) B) :
    ∃ a : Method q.setup, a.H = m.H ∧ a.ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (2+1) B ∧
      Gauge.crudePrice a = Gauge.crudePrice m ∧ Gauge.amplification a = Gauge.amplification m ∧
      a.C = m.C ∧ (∀ᶠ r in 𝓝[>] (0:ℝ), a.Localized r 1 (ceiling m.width.B)) ∧ Nonempty (Family a) ∧
      SegmentScreens W φ ψ a 2 B Y := by
  obtain ⟨K,hK,hu,h⟩ := capacity q.beta hβ
  have hc : 0 ≤ m.width.B := le_trans (by norm_num) m.width.wide
  obtain ⟨d⟩ := Direct.exists_list
  have hs : K*(8*(10*q.setup.δ)*(2*Shield.Frozen.margin m.H+1)) < 1 := by
    change K*(8*(10*q.δ)*(2*Shield.Frozen.margin m.H+1)) < 1
    have hβ' := q.beta
    have hd := q.pos
    have hH := m.pos
    have hK' := zero_lt_one.trans_le hK
    refine lt_of_le_of_lt ?_ h
    unfold Shield.Frozen.margin
    gcongr
  obtain ⟨i,hi⟩ := (segment_finite_scores W φ ψ m Y
    (L := 2) (by norm_num) hB hT hK hu hs hc d).exists
  refine ⟨method hc d i m,rfl,⟨hr.power,hr.spread,?_⟩,rfl,rfl,rfl,common hc d i m,⟨family hc d i m⟩,hi⟩
  intro w _ _ k y
  exact ((bank hc d i).list k).norm_le w y

variable (hβ : 0 < β) (hu : β ≤ 1/100000000)
include hβ hu in
theorem segment_make_wide (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (hT : TalentiSharpSobolev4) :
    ∃ (r : Seed.Plan β) (v : Method r.setup) (K : ℝ), ∀ B : ℝ, 0 < B → ∀ L Y : ℝ,
      ∃ (s : Seed.Plan β) (m : Method s.setup),
      β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Family m) ∧ 103 < m.H ∧
      m.ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (2+1) B ∧ Gauge.crudePrice m = Gauge.crudePrice v ∧
      Gauge.amplification m = Gauge.amplification v ∧ s.setup.loss.K = r.setup.loss.K ∧
      s.setup.δ = β/2 ∧ r.setup.δ = β/2 ∧ L ≤ m.C ∧
      Gauge.Board.frozenExponent s m.H K = Gauge.Board.frozenExponent r v.H K ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) ∧
      SegmentScreens W φ ψ m 2 B Y := by
  let b : Bank := {m := 1, list := fun _ => pulse (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)}
  let initial := b.method (control (plan hβ hu zero_lt_one).setup).some (Density.normalize (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩))
    zero_lt_one (show (0:ℝ) < 104 by norm_num)
  refine ⟨plan hβ hu zero_lt_one,initial,ceiling initial.width.B,?_⟩
  intro B hB L Y
  let m := { initial with C := max 1 L, size := zero_lt_one.trans_le (le_max_left _ _) }
  let R := 32*Collar.enlarge (m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (2+1) B)+1
  have hR : 0 < R := add_pos (mul_pos (by norm_num)
    (zero_lt_one.trans_le (Collar.enlarge_ge (m.separation_pos (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (2+1) B)))) zero_lt_one
  have hr : (slide hβ hu m hR).ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (2+1) B := by
    refine ⟨le_rfl,lt_add_one _,?_⟩
    intro w _ _ k y
    exact (b.list k).norm_le w y
  obtain ⟨a,ha,hr',he,hh,hc,hk,g,hs⟩ := segment_replace_wide (φ := φ) (ψ := ψ) W Y hT hB hu (half_le_self hβ.le) le_rfl hr
  have hl := (plan_cost hβ hu hR).trans (plan_cost hβ hu zero_lt_one).symm
  refine ⟨plan hβ hu hR,a,?_,half_le_self hβ.le,g,?_,hr',?_,?_,hl,rfl,rfl,?_,?_,hk,hs⟩
  · change β ≤ 10*(β/2)
    linarith
  · rw [ha]
    change (103:ℝ) < 104
    norm_num
  · rw [he,slide_price]
    rfl
  · rw [hh]
    rfl
  · rw [hc]
    exact le_max_right _ _
  · rw [Gauge.Board.frozenExponent,Gauge.Board.frozenExponent,ha,hl]
    rfl

end Critical.Shield.Alarm.Selection
