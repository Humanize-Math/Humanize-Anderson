import PaperAlignment.ShapeAlarmScore
import PaperAlignment.ShapeMasksTests

/-! Selection of the mean along a common subsequence of visits. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmAverage : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier}
  {β N K B L J κ : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm Topology TwoLoop.Return.FinitePart Set
open PointCut.Look (OnSegment)
variable {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

open OffBall.Source

theorem AdmissibleRecord.vary_direct (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, AdmissibleRecord W (χ n) q m L B J (v n).p) {k : ℕ} (hj : ∀ n, (v n).j ≤ k) :
    Nonempty (Direct.VaryStart W χ (L+1) B v k) := by
  choose c hc h using fun n => (e n).born
  refine ⟨⟨c,hc,hj,?_⟩⟩
  have he : Tendsto (fun n => |J| *(2*Real.pi)^2/length v n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hl.inv_tendsto_atTop.const_mul (|J| *(2*Real.pi)^2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) he
  let i := (v n).p.i
  have hs : i.strength ≤ 2*Real.pi := by
    have hu : ∀ a : Course (Space Ω) m, AdmissibleRecord W (χ n) q m L B J a →
        a.i.strength ≤ 2*Real.pi := by
      intro a ha
      obtain ⟨N,p,_,_,_,_,_,_,_,_,rfl⟩ := ha
      exact p.size.strength
    exact hu _ (e n)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  refine ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp (h n)).le.trans ?_
  change J*(i.strength/Real.sqrt i.length)^2 ≤ |J| *(2*Real.pi)^2/i.length
  rw [div_pow,Real.sq_sqrt i.length_pos.le,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ i.coupling_pos.le hs 2) (sq_nonneg _) (abs_nonneg _))
    i.length_pos.le

theorem SegmentPrefixControl.vary_average (h : SegmentPrefixControl W φ ψ q m L B J κ rates e)
    {e' : TailRange} (h₀ : SegmentPeelControl W φ ψ q m L B J κ rates e')
    (hb : 0 < B) (d : Family m) (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hχ : OnSegment χ φ ψ) (hv : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j) (t : Timing v) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ c ∈ Set.Icc (0:ℝ) K,
      Mark.Average (v ∘ ρ) (show (0:ℝ) < 1/4 by norm_num) c := by
  obtain ⟨ξ,hξ,h₀⟩ := extraction_of_frequently_atTop (SelectionBounds.vary_zero_mode h h₀ hb d.profiles d.moving hK hχ hv ha)
  have hc (n) : Mark.zeroMode (v (ξ n)) 0 ∈ Set.Icc (0:ℝ) K :=
    ⟨Mark.nonnegative (ha (ξ n)).1.origin _,h₀ n⟩
  obtain ⟨c,hc,γ,hγ,hh⟩ := isCompact_Icc.tendsto_subseq hc
  let ρ := ξ ∘ γ
  have hr : StrictMono ρ := hξ.comp hγ
  let u := v ∘ ρ
  have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
  have ha' (n) : CappedRecord W q m L B J κ ((χ ∘ ρ) n) (u n).p (u n).j := ha (ρ n)
  refine ⟨ρ,hr,c,hc,?_⟩
  exact Mark.vary_from_zeroMode d.profiles d.moving (hχ.sub ρ) (fun n => (ha' n).1.origin) hu
    (lt_min e.top zero_lt_one) (min_le_right _ _) e.rate e.strength (h.capped (hχ.sub ρ) hu ha')
    (restrictTiming t hr) hh

end Critical.Shield.Method
end
