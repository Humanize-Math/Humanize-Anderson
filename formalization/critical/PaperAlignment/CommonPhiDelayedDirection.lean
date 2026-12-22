import PaperAlignment.CommonPhiDelayedSelect

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiDelayedDirectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiDelayedDirectionRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiDelayedDirectionRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Only the measured expansions on a chosen bank of rotations remain
as a pointwise condition. Each scale and each trial use the physical
phase jet and the Gaussian displacement, including their covariance. -/
def MeasuredExpansion (a : Gauge W φ m B n) (hβ : β ≤ 1/100)
    (θ C : ℝ) (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix) : Prop :=
  ∀ p : AnchorSite a i (center i c M') Gₐ,
  ∃ (fit : Tangent.Radii.Fit n n θ) (hy : a.Account (Real.exp (2*n))),
  ∃ (ρ : ℝ) (hρ : 0 < ρ) (hr : ρ < 1/32) (R : p.Rotations θ),
    let t := p.physicalTable fit hβ hy
      (AnchorSite.measuredD fit hβ hρ hr R) (AnchorSite.measuredD_nonneg fit hβ hρ hr R)
    t.Expansions φ Gₐ C i.length c (coupling i.strength i.ε)

theorem phi_delayed_direction (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) {A x₀ : ℝ} (hx₀ : x₀ ≤ 1/3)
    (obs : Delayed.Observations W φ m A x₀ Cₘ J ha l hB d₀) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
      ∀ (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Delayed.Site a A x₀ Cₘ i c Gₐ M' →
        ∃ p : AnchorSite a i (center i c M') Gₐ,
          let r := p.interior.allowed.data
          r.i = i ∧ r.c = c ∧ r.G = M' ∧
           (MeasuredExpansion a hβ θ C i c Gₐ M' → p.MovingDirection C θ E d) := by
  obtain ⟨M,U,hU,hne,hb⟩ := Delayed.select hJ hδ obs
  filter_upwards [broad_window φ,eventually_ge_atTop (2:ℝ)] with C hW hC
  filter_upwards [hb] with b hb'
  obtain ⟨hcover,hobs⟩ := hb'
  let m' := Selection.method hB d₀ b m
  filter_upwards [phiPriorTest (W:=W) (φ:=φ) (m:=m')
    (by linarith only [hC] : 0 ≤ C) hE (sourceExponent m') d,hobs] with B hb hobs'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
    tendsto_natCast_atTop_atTop.eventually (hW Cₘ),
    tendsto_natCast_atTop_atTop.eventually
      (phi_chain (W:=W) (φ:=φ) (m:=m') (B:=B) hC hθ hs),
    tendsto_natCast_atTop_atTop.eventually (Interior.raw_trial W φ m' B),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((M:ℝ)/β)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (m'.width.B/m'.C+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (((M:ℝ)+1)^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*Cₘ*(2*Real.pi)^2)),
    eventually_ge_atTop (1:ℕ),hobs'] with n ht hw hr he' hn' hw' hM hN h1 htst
  intro a i c Gₐ G' hsite
  obtain ⟨hi,hₐ,hsym,hg,hm,hphys⟩ := hsite
  obtain ⟨hx,hnear⟩ := MovingCap.physical_guards hx₀ hsym hg hphys
  have p := site_of_near (x:=center i c G') (C:=2*Cₘ) (by positivity) hβ a hi.1
    (by simpa only [Nat.floor_natCast] using hi.2) hN hₐ
    (by rw [center_matrix hg]; exact hnear) hx rfl (hm.trans_eq (by simp only [center]; ring))
  obtain ⟨hi',hc,hg'⟩ := center_data p hg
  refine ⟨p,hi',hc,hg',?_⟩
  intro hest
  obtain ⟨fit,hy,ρ,hρ,hu,R,hex⟩ := hest p
  have hf := htst a i c Gₐ G' ⟨hi,hₐ,hsym,hg,hm,hphys⟩ p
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

#print axioms phi_delayed_direction
end Critical.Shield.Prescribed
