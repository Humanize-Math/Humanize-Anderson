import PaperAlignment.CommonPhiVarySource

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiVaryWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiVaryWindowRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiVaryWindowRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- The selected velocity controls increments uniformly on a neighborhood.
The reference is fixed within each increment, and allowed to vary across increments. -/
def AnchorSite.MovingDirection {i : Cutoff} (p : AnchorSite a i x Gₐ)
    (C θ E : ℝ) (d : ℕ) : Prop :=
  ∃ v : State,
    |v.1| * Tangent.Radii.radius n n θ 0 ^ 2 ≤ 2*n ∧
    |v.2.1 + coefficient Gₐ * (x.2.1^2)^2| ≤ Tangent.cost C*(x.2.1^2)^2*n^(-1/200:ℝ) ∧
    ‖v.2.2‖ ≤ 184*(1+C)*x.2.1^2*n^(-1/200:ℝ) ∧
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      MovingCap.SmallSlope p.index p.arc (AnchorSite.parameters i x,AnchorSite.coordinates Gₐ)
        v ((n^d)⁻¹) f (3 * Real.exp (-n/10))

theorem phi_strict_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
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
          ∃ (fit : Tangent.Radii.Fit (n:ℝ) n θ) (hy : a.Account (Real.exp (2*(n:ℝ)))),
          ∀ point : ℕ → Tangent.Match.Velocity MatrixData → ℝ, ∀ hp : ∀ j X, 0 ≤ point j X,
          let t := p.physicalTable fit hβ hy point hp
          let T := t.physicalReadings
          ∀ {ρ : ℝ} (hρ : 0 < ρ), ∀ hr : ρ < 1/32,
          t.Expansions φ Gₐ C i.length c (coupling i.strength i.ε) →
          (p.interior.phiPlane p.lower p.upper p.matrix).EarlierBudget (terminalFace a)
            (expense m (sourceExponent m)) J b ha l Z →
          (∀ X, Selected T C (coefficient Gₐ) n (coupling i.strength i.ε) X →
            Ends T C (coefficient Gₐ) n θ (coupling i.strength i.ε) X →
            Nonempty (p.KernelTrial
              (velocity n θ X) hρ hr (T.D (Tangent.Radii.count n n θ) X))) →
          p.MovingDirection C θ E d := by
  filter_upwards [broad_window φ,eventually_ge_atTop (2:ℝ)] with C hW hC
  filter_upwards [PhiPlane.finite_cover q m hB d₀ hJ hδ ha l Z small] with b hcover
  let m' := Selection.method hB d₀ b m
  filter_upwards [phiMovingTest (W:=W) (φ:=φ) (m:=m')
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
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3*((b:ℝ)+1)^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*Cₘ*(2*Real.pi)^2)),
    eventually_ge_atTop (1:ℕ)] with n ht hA hw hf hr he' hn' hw' hM hN h1
  intro a i hi Gₐ hₐ hsym hx G' hg hnear c hm
  have p := site_of_near (x:=center i c G') (C:=2*Cₘ) (by positivity) hβ a hi.1
    (by simpa only [Nat.floor_natCast] using hi.2) hN hₐ
    (by rw [center_matrix hg]; exact hnear) hx rfl (hm.trans_eq (by simp only [center]; ring))
  have fit : Tangent.Radii.Fit (n:ℝ) n θ := hf le_rfl (by linarith only [a.pos])
  obtain ⟨hi',hc,hg'⟩ := center_data p hg
  refine ⟨p,hi',hc,hg',fit,hA a,?_⟩
  intro point hpoint t T ρ hρ hu hex hf hh
  have hmass : |c-1| ≤ 2*Cₘ*(coupling i.strength i.ε)^2/(Real.exp (-i.length))^2 := by
    rw [entry_scale,div_eq_mul_inv,← inv_pow]
    nlinarith only [hm,abs_nonneg (c-1)]
  have hs' := hex.calibrated hw (by linarith only [hC]) hi.1 hi.2
    p.interior.coupling p.coupling_bound hmass p.matrix
  have ch := hr p hi.2 hₐ hs'
  obtain ⟨X,hx,hX⟩ := ch.selected
  obtain ⟨k⟩ := hh X hx hX
  obtain ⟨e⟩ := k.terminal (by exact_mod_cast h1)
  have tr := he' p.interior p.lower p.upper p.matrix p.index p.arc p.length
    (div_nonneg a.pos.le (by norm_num)) (e.ν : Measure e.Γ) e.d e.b (velocity n θ X) hρ e.residual
  have he := PhiPlane.exclusion _ hcover p.index hn' hw' hM hf
  have hf' := ht p hₐ hsym hρ hu ch he X hX tr
  exact ⟨velocity n θ X,hX.scalar,hX.noise,hX.matrix,hf'⟩

#print axioms phi_strict_window
end Critical.Shield.Prescribed
