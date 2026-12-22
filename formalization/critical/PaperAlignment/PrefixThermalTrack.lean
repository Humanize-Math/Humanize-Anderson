import PaperAlignment.PrefixThermalInterval
import Critical.MeanTrack
import Critical.MeanJumps

/-! Stationarity of the actual field and its derivative and the resulting mean transport on one arc. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance widthInstalledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1050000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable (r : Track v)

theorem mean_regular_σ (h : v.p.Origin W φ L B) (hmv : MovingProbes m) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Mean.Regular_σ μ₀ (r.field j x) (r.velocity j x) v.p.a x := by
  obtain ⟨_,hb⟩ := h.born
  obtain ⟨hl,hu⟩ := r.interval hx
  obtain ⟨T,hm,he,ht⟩ := hb.smooth_tape hmv ((hj.trans r.prior).trans_lt v.inside)
    hl hu (r.experiment h hj hx)
  refine ⟨r.mean_inputs h hj hx,OffBall.Source.Scan.field_real r h hj hx,
    Force.tape_stationary_σ W φ v.p.i m v.p.r j T hm he ht x,
    Force.tape_stationary_σ W φ v.p.i m v.p.r j (fun z => T z * connector v.p.a x * T z) ?_ ?_ ?_ x⟩
  · intro u
    exact measurable_operator_apply_random _ hm
      ((connector v.p.a x).measurable.comp (hm u))
  · intro z
    rw [velocity,he]
  · intro a t f
    simp only [ContinuousLinearMap.mul_apply,ht,shift_connector]

variable {r : Track v}
theorem mean_valid_σ (h : v.p.Origin W φ L B) (hmv : MovingProbes m) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Mean.Valid_σ μ₀ (r.field j x) x := by
  have hh := r.mean_regular_σ h hmv hj hx
  obtain ⟨C,hC,hb⟩ := r.bounded h hj
  exact ⟨⟨fun _ => hh.input.measurable,C,hC,fun _ z => (hb x hx z).1⟩,
    Mean.even_σ hh.field hh.real hh.input.symm,hh.field⟩

def MeanJumps_σ (r : Track v) (y E : ℝ) : Prop :=
  ∀ j < r.k, let x := r.logRadius (j+1)
    Mean.price_σ μ₀ (r.field (j+1) x) y ≤ Mean.price_σ μ₀ (r.field j x) y + E

theorem mean_interval_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Track v) {j : ℕ} {x y : ℝ}, v.p.Origin W φ L B → MovingProbes m → j ≤ r.k →
      x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) → x ≤ y →
      Real.exp y ≤ 1 → 2*Real.pi*Real.exp y ≤ 1 →
      ∀ F : ℝ → ℝ, IntegrableOn F (Ioc (r.logRadius j) x) →
      (∀ t ∈ Ioo (r.logRadius j) x, due_σ (supply P) (r.field j t) t y ≤ F t) →
      Mean.price_σ (supply P) (r.field j x) y ≤ Mean.price_σ (supply P) (r.field j (r.logRadius j)) y +
        C*∫ t in Ioc (r.logRadius j) x, F t := by
  obtain ⟨C,hC,h⟩ := Mean.interval_σ
  refine ⟨C,hC,?_⟩
  intro β Ω _ P W φ q m L B scope v r j x y ho hv hj hx hy hr hπ F hF hd
  obtain ⟨G,hG,_,he⟩ := ho.reference j
  have hs {t} (ht : t ∈ Ioo (r.logRadius j) x) :
      t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨ht.1.le,ht.2.le.trans hx.2⟩
  have hh := h (μ := supply P) hG he (r.partial_segment ho hj) hx hy hr hπ
  have h₀ : r.logRadius j ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨le_rfl,r.ordered j hj⟩
  simp only [Function.comp_apply,clipTime,fixTime_same h₀,fixTime_same hx] at hh
  apply hh _ F hF
  · intro t ht
    rw [fixTime_same (hs ht)]
    exact hd t ht
  · intro t ht
    rw [fixTime_same (hs ht)]
    exact r.mean_regular_σ ho hv hj (hs ht)

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
