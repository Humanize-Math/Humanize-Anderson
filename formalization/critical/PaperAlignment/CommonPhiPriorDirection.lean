import PaperAlignment.CommonPhiPathCompact
import PaperAlignment.CommonPhiPriorReplay

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPriorDirectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
open Alarm Method
open scoped ScoreNoise ContinuousMap ENNReal
open Tangent.Cylindrical
set_option synthInstance.maxHeartbeats 150000
local instance commonPhiPriorDirectionRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPriorDirectionRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Actual annular rotations and the measured L^128 kernel norms.
There is no independent array of bounds on those norms. -/
def JointEstimates (a : Gauge W φ m B n) (hβ : β ≤ 1/100)
    (θ C J : ℝ) (b : ℕ) {α : ℝ} (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (U : ℕ → ℕ → Finset ℕ) (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix) : Prop :=
  ∀ (p : AnchorSite a i (center i c M') Gₐ) (fit : Tangent.Radii.Fit n n θ)
    (hy : a.Account (Real.exp (2*n))),
  (p.interior.phiPlane p.lower p.upper p.matrix).PhysicalJoint (terminalFace a)
      (expense m (sourceExponent m)) J b ha l Z U ∧
  ∃ (ρ : ℝ) (hρ : 0 < ρ) (hr : ρ < 1/32) (R : p.Rotations θ),
    let t := p.physicalTable fit hβ hy
      (AnchorSite.measuredD fit hβ hρ hr R) (AnchorSite.measuredD_nonneg fit hβ hρ hr R)
    t.Expansions φ Gₐ C i.length c (coupling i.strength i.ε)

theorem phi_joint_direction (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (U : ℕ → ℕ → Finset ℕ) (hU : ∀ i j u, u ∈ U i j → j ≤ u)
    (hne : ∀ i j, (U i j).Nonempty)
    (small : ∀ i, Tendsto (Z i) atTop (𝓝 0)) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
      ∀ i : Cutoff, i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ Gₐ : KineticMatrix, matrixCube Gₐ (1/128) → (∀ l k, Gₐ l k = Gₐ k l) →
      |i.y*Real.sqrt Gₐ.det/i.length - 1| ≤ 1/4 →
      ∀ M' : KineticMatrix, (∀ a b, M' a b = M' b a) →
      (∀ l k, |M' l k - Gₐ l k| ≤ ((n:ℝ)^4)⁻¹) →
      ∀ c : ℝ, |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2 →
        ∃ p : AnchorSite a i (center i c M') Gₐ,
          let r := p.interior.allowed.data
          r.i = i ∧ r.c = c ∧ r.G = M' ∧
           (JointEstimates a hβ θ C J b ha l Z U i c Gₐ M' → p.MovingDirection C θ E d) := by
  filter_upwards [broad_window φ,eventually_ge_atTop (2:ℝ)] with C hW hC
  filter_upwards [PhiPlane.bank_cover q m hB d₀ hJ hδ ha l Z U hU small] with b hcover
  let m' := Selection.method hB d₀ b m
  filter_upwards [phiPriorTest (W:=W) (φ:=φ) (m:=m')
    (by linarith only [hC] : 0 ≤ C) hE (sourceExponent m') d] with B hb
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
    tendsto_natCast_atTop_atTop.eventually (Gauge.account W φ m' B),
    tendsto_natCast_atTop_atTop.eventually (hW Cₘ),
    tendsto_natCast_atTop_atTop.eventually (Tangent.Radii.fits hθ (by linarith only [hs])),
    tendsto_natCast_atTop_atTop.eventually
      (phi_chain (W:=W) (φ:=φ) (m:=m') (B:=B) hC hθ hs),
    tendsto_natCast_atTop_atTop.eventually (Interior.raw_trial W φ m' B),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((b:ℝ)/β)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (m'.width.B/m'.C+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (((b:ℝ)+1)^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*Cₘ*(2*Real.pi)^2)),
    eventually_ge_atTop (1:ℕ)] with n ht hA hw hf hr he' hn' hw' hM hN h1
  intro a i hi Gₐ hₐ hsym hx G' hg hnear c hm
  have p := site_of_near (x:=center i c G') (C:=2*Cₘ) (by positivity) hβ a hi.1
    (by simpa only [Nat.floor_natCast] using hi.2) hN hₐ
    (by rw [center_matrix hg]; exact hnear) hx rfl (hm.trans_eq (by simp only [center]; ring))
  have fit : Tangent.Radii.Fit (n:ℝ) n θ := hf le_rfl (by linarith only [a.pos])
  obtain ⟨hi',hc,hg'⟩ := center_data p hg
  refine ⟨p,hi',hc,hg',?_⟩
  intro hest
  obtain ⟨hf,ρ,hρ,hu,R,hex⟩ := hest p fit (hA a)
  have hmass : |c-1| ≤ 2*Cₘ*(coupling i.strength i.ε)^2/(Real.exp (-i.length))^2 := by
    rw [entry_scale,div_eq_mul_inv,← inv_pow]
    nlinarith only [hm,abs_nonneg (c-1)]
  have hs' := hex.calibrated hw (by linarith only [hC]) hi.1 hi.2
    p.interior.coupling p.coupling_bound hmass p.matrix
  have ch := hr p hi.2 hₐ hs'
  obtain ⟨X,hx,hX⟩ := ch.selected
  have hfin := AnchorSite.finite_schedule fit hβ hρ hu R
  obtain ⟨k⟩ := AnchorSite.schedule_trial fit hβ hρ hu R hfin X hX.speed
  obtain ⟨e⟩ := k.terminal (by exact_mod_cast h1)
  have tr := he' p.interior p.lower p.upper p.matrix p.index p.arc p.length
    (div_nonneg a.pos.le (by norm_num)) (e.ν : Measure e.Γ) e.d e.b (velocity n θ X) hρ e.residual
  have he : p.interior.Before p.lower p.upper p.matrix (terminalFace a)
      (expense m' (sourceExponent m')) :=
    fun hK hclip => PhiPlane.joint_first _ hne hcover p.index hn' hw' hM hK hclip
      (PhiPlane.physical_joint _ hU hf)
  have hf' := ht p hₐ hsym hρ hu ch he X hX tr
  exact ⟨velocity n θ X,hX.scalar,hX.noise,hX.matrix,hf'⟩

end Critical.Shield.Prescribed
