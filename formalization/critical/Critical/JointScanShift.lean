import Critical.JointScanProbe
import Critical.AlarmForceStationary

/-! Joint stationarity of two centered readings on different pre-change
arcs. The shorter tape is read by restricting the longer one. No
pointwise transformation of the white noise sample space is used. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

variable {l : ℕ}

def amount (μ : Measure (Space Ω)) (c : ℝ) (F G : UnitTorusL2)
    (V : Space Ω → UnitTorusOperator) :=
  centeredKernelStatistic μ (fun z => c * Flux.pair F G (V z))

theorem coupled (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (i : Cutoff)
    {N τ : ℝ} (u : Seed.Mesh q.setup N τ) (hj : j ≤ l) (c : ℝ)
    (F G : UnitTorusL2) (z : UnitTorus) (V : Space Ω → UnitTorusOperator)
    (U : Tape j → UnitTorusOperator)
    (hm : ∀ f, Measurable (fun t => U t f))
    (he : ∀ y, V y = U (m.data W φ i u j y))
    (ht : ∀ p f, U (move z p) (torusTranslationIsometry z f) =
      torusTranslationIsometry z (U p f)) :
    let T := torusTranslationIsometry z
    let D := m.data W φ i u l
    ∃ Y : Tape l → ℝ, Measurable Y ∧
      amount (supply P) c (T F) (T G) V = Y ∘ D ∧
      amount (supply P) c F G V = Y ∘ (move z ∘ D) := by
  intro T D
  let proj (p : Tape l) : Tape j := fun b => p ⟨b.val,by omega⟩
  have hp : Measurable proj := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let ν := (supply P).map D
  have hd : MeasurePreserving D (supply P) ν := ⟨m.data_measurable W φ i u l,rfl⟩
  have hw : MeasurePreserving (move z ∘ D) (supply P) ν := (tape_preserving W φ i m u l z).comp hd
  let X (p : Tape l) := c * Flux.pair (T F) (T G) (U (proj p))
  have hx : Measurable X := measurable_const.mul (Complex.continuous_re.measurable.comp
    ((innerSL ℂ (T F)).measurable.comp ((hm (T G)).comp hp)))
  have pull {d : Space Ω → Tape l} (h : MeasurePreserving d (supply P) ν) :
      centeredKernelStatistic (supply P) (X ∘ d) = centeredKernelStatistic ν X ∘ d := by
    funext y
    have hu := integral_map h.measurable.aemeasurable
      (hx.aestronglyMeasurable (μ := (supply P).map d))
    rw [h.map_eq] at hu
    simp only [centeredKernelStatistic,Function.comp_apply,hu]
  refine ⟨centeredKernelStatistic ν X,hx.sub_const _,?_,?_⟩
  · rw [← pull hd,amount]
    apply congrArg (centeredKernelStatistic (supply P))
    funext y
    rw [he y]
    rfl
  · rw [← pull hw,amount]
    apply congrArg (centeredKernelStatistic (supply P))
    funext y
    change c * Flux.pair F G (V y) =
      c * Flux.pair (T F) (T G) (U (move z (m.data W φ i u j y)))
    rw [he y,Flux.pair_apply,Flux.pair_apply,ht,T.inner_map_map]

theorem coupled_law (h : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hj : j ≤ l) (hl : l ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    {y : ℝ} (hy : y ∈ Icc (r.logRadius l) (r.logRadius (l+1)))
    (c : ℝ) (F G : UnitTorusL2) (z : UnitTorus) (t : ℝ) :
    let T := torusTranslationIsometry z
    let gain (a b : UnitTorusL2) (u : Space Ω) :=
      amount (supply P) c a b (r.field l y) u - amount (supply P) c a b (r.field j x) u
    (supply P).real {u | t < |gain (T F) (T G) u|} =
      (supply P).real {u | t < |gain F G u|} := by
  intro T gain
  obtain ⟨_,hb⟩ := h.born
  have h₀ := (hl.trans r.prior).trans_lt v.inside
  obtain ⟨U,hm,he,ht⟩ := hb.smooth_tape hmv h₀ (r.interval hy).1 (r.interval hy).2
    (r.experiment h hl hy)
  obtain ⟨V,hm',he',ht'⟩ := hb.smooth_tape hmv (hj.trans_lt h₀) (r.interval hx).1 (r.interval hx).2
    (r.experiment h (hj.trans hl) hx)
  obtain ⟨Y,hY,h₁,h₂⟩ := coupled W φ m v.p.i v.p.r (le_refl l) c F G z _ U hm he (ht z)
  obtain ⟨Z,hZ,h₃,h₄⟩ := coupled W φ m v.p.i v.p.r hj c F G z _ V hm' he' (ht' z)
  let D := m.data W φ v.p.i v.p.r l
  let s := {u | t < |Y u - Z u|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (hY.sub hZ).abs
  have hi := tape_preserving W φ v.p.i m v.p.r l z
  have hd := m.data_measurable W φ v.p.i v.p.r l
  unfold gain T
  rw [h₁,h₂,h₃,h₄]
  change (supply P).real (D ⁻¹' s) = (supply P).real ((move z ∘ D) ⁻¹' s)
  rw [measureReal_def,measureReal_def,← Measure.map_apply hd hs,
    ← Measure.map_apply (hi.measurable.comp hd) hs,← Measure.map_map hi.measurable hd,hi.map_eq]

end Critical.Shield.Alarm.OffBall.Source.Scan
