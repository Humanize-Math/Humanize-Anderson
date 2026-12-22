import PaperAlignment.ShapeChordSpan

/-! The fixed-reference Fourier response, with an arbitrary bounded
measurable weight including the centered scalar observation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

open Shield.Reset LinearFlow
local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
variable (h : (F.pinned r₀).Room w)
local notation "c₀" => h.contact p.bound p.arc
variable (U : Shield.Reset.Reference (h.contact p.bound p.arc))

local notation "E₀" => h.safe (F.grid.firstFace y)
local notation "R₀" => (t₀)/(β/2)

def modePrice (k : Grid 4) :=
  let a := Reference.coefficient (t₀) U.G k
  a^2*(R₀) + |a|

theorem mode_meas (k : Grid 4) : Measurable (markedMode p h U k) := by
  exact (measurable_const.mul (Complex.continuous_re.measurable.comp
    ((innerSL ℂ (e k)).measurable.comp (U.measurable.apply_continuousLinearMap (e k))))).sub
      measurable_const

theorem mode_bound (k : Grid 4) (z : ℕ → Ω) : |markedMode p h U k z| ≤ modePrice p h U k := by
  unfold markedMode Meter.diagonal Meter.entry modePrice
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)) (sq_nonneg _)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one k,one_mul]
  exact state_price p h U k z

theorem mode_mem (k : Grid 4) :
    MemLp (markedMode p h U k) 2 ν₀ := by
  refine MemLp.of_bound (mode_meas p h U k).aestronglyMeasurable (modePrice p h U k)
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact mode_bound p h U k z

def centered (z : ℕ → Ω) := markedMode p h U 0 z - ∫ r, markedMode p h U 0 r ∂ν₀

theorem centered_meas : Measurable (centered p h U) :=
  (mode_meas p h U 0).sub measurable_const

theorem centered_price :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |centered p h U z| ≤ B := by
  refine ⟨|modePrice p h U 0| + |∫ r, markedMode p h U 0 r ∂ν₀|,by positivity,?_⟩
  intro z
  exact (abs_sub _ _).trans (add_le_add ((mode_bound p h U 0 z).trans (le_abs_self _)) le_rfl)

variable {l : ℝ} (ha : ∀ n, (F.pinned (rₐ n)).Room (w + θ n • v))
  (V : ∀ n, Shield.Reset.Reference ((ha n).contact (reroute p (rₐ n)).bound (reroute p (rₐ n)).arc))
  (hG : ∀ n, (V n).G = U.G) (h₂ : v.1 = 0)
  (hc : Chord θ (fun n => (rₐ n).val) (fun _ => r₀.val) r₀.val l)
  (ht : Tendsto θ atTop (𝓝 0))

variable (hl : ∀ n, (rₐ n).val = r₀.val + θ n*l) (hn : ∀ n, θ n ≠ 0)

theorem modeDiff_meas (k : Grid 4) (n : ℕ) :
    Measurable (modeDiff p h U ha V k n) :=
  ((mode_meas (reroute p (rₐ n)) (ha n) (V n) k).sub (mode_meas p h U k)).div_const _

include hG h₂ ht hl hn in
theorem mode_data (k : Grid 4) :
    (∀ n, ∀ᵐ z ∂ν₀, |modeDiff p h U ha V k n z| ≤ modeFee p h U v l k z) ∧
    (∀ᵐ z ∂(ν₀).restrict (E₀), Tendsto (fun n => modeDiff p h U ha V k n z) atTop
      (𝓝 (modeRate p h U v l k z))) := by
  have hc' : Chord θ (fun n => (rₐ n).val) (fun _ => r₀.val) r₀.val l := by
    have hc'' := Chord.directional l (Eventually.of_forall hn) ht (tendsto_const_nhds (x:=r₀.val))
    rw [show (fun n => (rₐ n).val) = (fun n => r₀.val + θ n • l) from funext hl]
    exact hc''
  refine ⟨fun n => mode_dominated p h U ha V hG h₂ hl k n (hn n),?_⟩
  filter_upwards [ae_restrict_of_ae (mode_limit p h U ha V hG h₂ hc' ht k),
    ae_restrict_mem (h.safe_meas p.bound)] with z hz hs
  exact hz hs

include hG h₂ ht hl hn in
theorem mode_integral (k : Grid 4) {Y : (ℕ → Ω) → ℝ} (hY : Measurable Y)
    {K : ℝ} (hp : 0 ≤ K) (hK : ∀ z, |Y z| ≤ K) :
    IntegrableOn (fun z => Y z * modeRate p h U v l k z) (E₀) ν₀ ∧
    Tendsto (fun n => ∫ z in (E₀), Y z * modeDiff p h U ha V k n z ∂ν₀)
      atTop (𝓝 (∫ z in (E₀), Y z * modeRate p h U v l k z ∂ν₀)) := by
  obtain ⟨hc',hx⟩ := mode_data p h U ha V hG h₂ ht hl hn k
  have hi := ((modeFee_moment p h U v l k (n:=2) (by decide)).integrable
    (by norm_num)).const_mul K
  let d := fun n z => Y z * modeDiff p h U ha V k n z
  let r := fun z => Y z * modeRate p h U v l k z
  have hm (n) : AEStronglyMeasurable (d n) ((ν₀).restrict (E₀)) :=
    (hY.mul (modeDiff_meas p h U ha V k n)).aestronglyMeasurable
  have hb (n) : ∀ᵐ z ∂(ν₀).restrict (E₀), ‖d n z‖ ≤ K * modeFee p h U v l k z := by
    filter_upwards [ae_restrict_of_ae (hc' n)] with z hz
    dsimp only [d]
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hK z) hz (abs_nonneg _) hp
  have hl' : ∀ᵐ z ∂(ν₀).restrict (E₀), Tendsto (fun n => d n z) atTop (𝓝 (r z)) :=
    hx.mono fun z hz => hz.const_mul _
  refine ⟨hi.integrableOn.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl') ?_,
    tendsto_integral_of_dominated_convergence _ hm hi.integrableOn hb hl'⟩
  filter_upwards [hl',ae_all_iff.mpr hb] with z hz he
  exact le_of_tendsto hz.norm (.of_forall he)

end ShapeGauges
end Critical.Shield.Method.Vary
end