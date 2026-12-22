import PaperAlignment.ShapeChordEnergy
import PaperAlignment.ShapeChordSample
import Critical.TangentFlowGuardBoard

/-! An account uniform along the full shape segment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveAccountOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot Critical.Shape
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

theorem shape_field_square (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : Shape) {a : ℝ}, 0 < a → ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      ∀ {u v : RollingNoise.Range a}, RollingNoise.Box.Fits R u → RollingNoise.Box.Fits R v →
      let χ := segment φ ψ r.val r.property
      Integrable (fun z => ‖χ.sample (Seed.copy W 0) u z - χ.sample (Seed.copy W 0) v z‖^2) ν₀ ∧
        (∫ z, ‖χ.sample (Seed.copy W 0) u z - χ.sample (Seed.copy W 0) v z‖^2 ∂ν₀)
          ≤ K*R⁻¹^12 * dist u v ^ 2 := by
  let V := Seed.copy W 0
  obtain ⟨K,hK,h⟩ := RollingNoise.Box.field_square φ V
  obtain ⟨L,hL,h'⟩ := RollingNoise.Box.field_square ψ V
  refine ⟨2*(K+L),by positivity,?_⟩
  intro r a ha R hR hr u v hu hv χ
  obtain ⟨hi,hb⟩ := h ha hR hr hu hv
  obtain ⟨hi',hb'⟩ := h' ha hR hr hu hv
  let d (ρ : UnitTorusMollifier) z := ρ.sample V u z - ρ.sample V v z
  have he : ∀ᵐ z ∂ν₀, ‖d χ z‖^2 ≤
      2*(‖d φ z‖^2+‖d ψ z‖^2) := by
    filter_upwards [sample_segment φ ψ (ha.trans_le u.property.1) r.property V,
      sample_segment φ ψ (ha.trans_le v.property.1) r.property V] with z h₁ h₂
    have hu' : d χ z = (1-r.val) • d φ z + r.val • d ψ z := by
      unfold d χ
      rw [h₁,h₂,shapeNoise,shapeNoise,sub_smul,one_smul]
      simp only [smul_sub]
      abel
    rw [hu']
    have hv' : ‖(1-r.val) • d φ z + r.val • d ψ z‖ ≤ ‖d φ z‖ + ‖d ψ z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr r.property.2),
        Real.norm_of_nonneg r.property.1]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ r.property.1))
        (mul_le_of_le_one_left (norm_nonneg _) r.property.2)
    refine (pow_le_pow_left₀ (norm_nonneg _) hv' 2).trans ?_
    nlinarith only [sq_nonneg (‖d φ z‖-‖d ψ z‖)]
  have hm := (((χ.measurable_sample V u).sub (χ.measurable_sample V v)).norm.pow_const 2)
  have hc := (hi.add hi').const_mul (2:ℝ)
  have hu' : Integrable (fun z => ‖d χ z‖^2) ν₀ := hc.mono' hm.aestronglyMeasurable
    (he.mono fun _ hz => by rw [Real.norm_of_nonneg (by positivity)]; exact hz)
  refine ⟨hu',(integral_mono_ae hu' hc he).trans ?_⟩
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hi hi']
  exact (mul_le_mul_of_nonneg_left (add_le_add hb hb') (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem shape_account (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ (r : Shape) (s : Gauge W (segment φ ψ r.val r.property) m B A),
      s.Account (Real.exp (2*A)) := by
  obtain ⟨K,hK,h⟩ := shape_field_square W φ ψ
  filter_upwards [eventually_ge_atTop (8*((2+1)+B+1)+2),eventually_ge_atTop K,
    eventually_ge_atTop (q.setup.potential+1),eventually_ge_atTop (‖e₀‖^2),
    eventually_ge_atTop (1/(β/2)),eventually_ge_atTop B] with A hn hk ht he hg hb
  intro r s
  have ha : A ≤ Real.exp (2*A) := by linarith only [s.pos,Real.add_one_le_exp (2*A)]
  refine ⟨s.large.trans ha,rfl,hg.trans ha,he.trans ha,ht.trans ha,?_,hb.trans ha,?_⟩
  · have hs : Real.exp (-6*A) ≤ s.startTime :=
      micro_bottom (by norm_num) (s.start 0).hb hn (by rw [record_length]; linarith only [s.pos])
    refine (one_div_le_one_div_of_le (Real.exp_pos _) hs).trans_eq ?_
    rw [one_div,← Real.exp_neg,← Real.exp_nat_mul]
    norm_num
    ring_nf
  · intro a ha' R hr hr' u v hu hv
    obtain ⟨hi,hb'⟩ := h r ha' hr hr' hu hv
    exact ⟨hi,hb'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hk.trans ha) (by positivity)) (sq_nonneg _))⟩


theorem shape_switch_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ (F : ShapeGauges W φ ψ m B A) (r : Shape), Board.ReadySwitch (F.pinned r) := by
  filter_upwards [shape_account W φ ψ m B,Real.tendsto_exp_atTop.eventually (eventually_ge_atTop 20),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop q.setup.potential),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2/β)),eventually_ge_atTop (40:ℝ)]
    with A ha hL hV hβ hA F r
  exact ⟨hA,ha r _,fun {_} h {_} hj {_} hy => h.column_control (ha r _) hL hV hβ hj hy⟩

end ShapeGauges
end Critical.Shield.Method.Vary
