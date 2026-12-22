import PaperAlignment.ShapeArrayIntervals
import PaperAlignment.ShapeArrayStep
import Critical.TransitArcPaired

/-! A common instrument for two arrays whose upper boundaries and
initial masses are unrelated. All input on the two arrays is separate. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 855000
set_option synthInstance.maxHeartbeats 95000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
open Alarm Alarm.Selection Vary Vary.Gauge Body.Link Vary.Batch
variable {J A H κ D : ℝ} {w z : ℕ → ℕ → Record.Box}

variable {q φ W d B s m}

theorem array_pair (hσ : 0 < q.massRate) (hη : 0 < q.η) (hκ : 0 < κ) (hD : 0 < D)
    (hr : q.ArrayReach φ W d B s m J H κ D)
    (hw : ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.StripRead φ W d B s m H D (w n) j)
    (hz : ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.StripRead φ W d B s m H D (z n) j)
    (hseg : ∀ᶠ j in atTop, q.EndSegments φ W d B s m J (4*(2*H)) j)
    {R T δ L ξ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hu : δ < 1)
    (hL : 0 < L) (hξ : 2*ξ+δ < 1/2) (hK : Ample (A/2)) (hP : L ≤ (A/2)/4)
    {γ : ℝ} {a : Seed.Plan γ} {e : Method a.setup} (hγ : d.s.β ≤ γ)
    (hfast : Gauge.FastWindow W φ e B R T)
    (hcost : ZeroCosts W φ e B R T A δ L ξ)
    (hp : ∀ᶠ j in atTop, ∀ᶠ n in atTop, RegularEdge d.s.β D j (w n) →
      DirectMeter W φ e B R T (24*κ) j (w n))
    (hy : ∀ᶠ j in atTop, ∀ᶠ n in atTop, RegularEdge d.s.β D j (z n) →
      DirectMeter W φ e B R T (24*κ) j (z n)) :
    ∃ (b : PairDirections) (A δ ρ κ c : ℝ),
      1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        q.PairStep φ (Seed.copy W 0) b (w n) (z n) j A δ ρ κ c := by
  let a₀ := q.dualAlign φ W d B s m J (4*(2*H))
  let b := q.physicalDirections φ W d B s m (q.radialChoice d B s) a₀
  let r := q.jointRate d
  let c := min q.massRate (r/4)
  have hr' : 0 < r := q.jointRate_pos d hσ s.beta
  have hh : r ≤ d.s.β/1000 := min_le_right _ _
  have hs : 20*r ≤ 1 := by linarith only [hh,s.short]
  have hc : 2*c < r := by linarith only [hr',show c ≤ r/4 from min_le_right _ _]
  have hC := zero_lt_one.trans_le (Seed.View.one s.half)
  have hstep := interval_step (δ := δ) (κ := 24*κ) a₀ hσ hseg hA hr' hs hC hc
  have hcomp := hfast.comparisons (κ := 24*κ) hA hδ hu hL hξ hK hP D
  have hinterval := array_intervals hσ hκ hr hw hz
  have hfin := array_steps (φ := φ) (W := Seed.copy W 0) (q := q) (b := b)
    hA hσ (show c ≤ q.massRate from min_le_left _ _)
  refine ⟨b,A,δ,q.η,24*κ,c,hA,hδ,hη,by positivity,lt_min hσ (by positivity),?_⟩
  filter_upwards [hstep,hcomp,hinterval,hfin,hw,hz,hp,hy,hcost D hD,
    scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with j h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⟨g,g',hg,hg'⟩ hN
  filter_upwards [h₂,h₄,h₅,h₆,h₇] with n hint hx hz hp hy
  obtain ⟨hl,hh⟩ := hx.ends hz
  have he : d.s.β/2 ≤ γ/2 := by linarith only [hγ]
  have hl' := extend_ends hl he
  have hh' := extend_ends hh he
  refine h₃ (h₀ hx.facts hz.facts (h₁ _ _ (extend_ends hl' (by linarith only [a.beta])) hh' ?_) hint)
  exact ⟨g,g',hg _ _ hl',hg' _ _ hh',(hp hx.edge).fixed hN hA g g',(hy hz.edge).fixed hN hA g g'⟩

end Critical.Trajectory.Chart
