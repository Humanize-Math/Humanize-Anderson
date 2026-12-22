import Critical.OriginMassScreen

/-! Separate the moving mask contribution without replacing it by a
deterministic operator norm on all of the microscopic cells. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMassMeterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y
local notation "c₀" => h.contact p.bound p.arc
open Outer.Modulation
local notation "H" => UnitTorusL2
local notation "ν₁" => Seed.product P

def insertionAt (v : Input) (k : I) (z : ℕ → Ω) :=
  ⟪h.earlierJet (k₀) v z (waveAt (c₀) z k : H),(waveAt (c₀) z k : H)⟫_ℂ

theorem response_test (v : Input) (k : I) (z : ℕ → Ω) :
    p.responseAt h v k z =
      testingAt v.2.1 (h.jet v s.surface (k₀) z) (waveAt (c₀) z k) := by
  rw [← factor_response,h.split_derivative,response_cross (c₀) z _ _ (h.roughAt z)]
  simp only [responseAt,linearAt,quadraticAt,residualAt,sub_eq_add_neg]

def scalarMove (σ : ℝ) : Input :=
  (0,(1/σ^2,0,0),0)

theorem scalar_forward (σ g : ℝ) :
    forward σ g (0,1,0,0) = scalarMove σ := by
  simp [forward,scalarMove]

theorem scalar_response (σ : ℝ) (k : I) (z : ℕ → Ω) :
    p.responseAt h (scalarMove σ) k z =
      -(1/σ^2)*(waveSquare (c₀) k z).re - (p.insertionAt h (scalarMove σ) k z).re := by
  let v := scalarMove σ
  have he (f : UnitTorusDomain) : kineticJet v.2.1 f = 0 := by
    have hh := kineticJet_bound v.2.1 f
    have hv : Trajectory.Body.kinetic v.2.1 = 0 := rfl
    rw [hv,norm_zero,mul_zero,zero_mul] at hh
    exact norm_le_zero_iff.mp hh
  have hr : h.roughJet v z = 0 := by
    simp [Room.roughJet,Room.rawJet,v,scalarMove]
  change p.responseAt h v k z = _
  rw [response_test,h.split_derivative,hr,zero_add,testingAt,he,zero_add,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul]
  change -(1/σ^2*(waveSquare (c₀) k z).re+(p.insertionAt h (scalarMove σ) k z).re) = _
  ring

theorem scalar_bound (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ)
    (hj : s.grid.firstFace y < s.grid.k) (hr : 0 ≤ R) (ha : h.Activation (k₀) R)
    (hi : h.data.i.ε * φ.radius < 1 / 2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    {E : (ℕ → Ω) → ℝ} (he : Integrable E ν₀) (hn : ∀ z, 0 ≤ E z)
    (hc : ∀ z ∈ h.safe (k₀), ‖deltaC (p.insertionAt h (scalarMove σ)) k z‖ ≤ E z) :
    let F := p.spectrum h hw σ (0,1,0,0)
    let L := h.liftCost (k₀) R (c₀).S
    |2*F 0-F k-F (-k)| ≤ (1/σ^2)*(4*(c₀).S*L*(2+L)) + ∫ z, E z ∂ν₀ := by
  intro F L
  let G := p.responseAt h (scalarMove σ)
  let μ := (ν₀).restrict (h.safe (k₀))
  have hf (l) : F l = ∫ z, G l z ∂μ := by
    unfold F
    rw [p.spectrum_expansion,scalar_forward]
  have hg (l) : Integrable (G l) μ := p.response_int h hw _ l
  have h₀ : Integrable (fun z => 2*G 0 z-G k z) μ := ((hg 0).const_mul 2).sub (hg k)
  obtain ⟨U,hu,hb,hv⟩ := h.square_bound hj p.arc hr ha hi k hk
  let Q := fun z => (1/σ^2)*U z + E z
  have hq : Integrable Q ν₀ := (hu.const_mul _).add he
  have hq' : ∀ z, 0 ≤ Q z := fun z => add_nonneg
    (mul_nonneg (by positivity) ((norm_nonneg _).trans (hv z))) (hn z)
  have he' : (∫ z, Q z ∂μ) ≤ _ := setIntegral_le_integral hq (.of_forall hq')
    (s := h.safe (k₀))
  rw [hf,hf,hf,← integral_const_mul,← integral_sub ((hg 0).const_mul _) (hg k),
    ← integral_sub h₀ (hg (-k)),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hq.integrableOn ?_).trans (he'.trans ?_)
  · filter_upwards [ae_restrict_mem (h.safe_meas p.bound)] with z hz
    have hd := (Complex.abs_re_le_norm _).trans (hc z hz)
    have ht := (Complex.abs_re_le_norm _).trans (hv z)
    have hv' : 0 ≤ 1/σ^2 := by positivity
    simp only [G,Real.norm_eq_abs,scalar_response,Q,deltaC,Complex.add_re,
      Complex.sub_re,two_mul,abs_le] at hd ht ⊢
    constructor <;> linarith only [hd, mul_le_mul_of_nonneg_left ht.1 hv',
      mul_le_mul_of_nonneg_left ht.2 hv']
  · unfold Q
    rw [integral_add (hu.const_mul _) he,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
