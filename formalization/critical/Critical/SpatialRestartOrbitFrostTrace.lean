import Critical.SpatialRestartOrbitFrostWhole

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostTraceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

variable {n : ℕ} {Y F : ℝ → Modes.Sample (ℕ → Ω)}


open Trajectory.FirstContact.Outer.Residual

variable {Q : (ℕ → Ω) → UnitTorusOperator}

local notation "τ" => RealAxis.HeatSymbol.time


/-- The full derivative inherits the deterministic spatial decay of the
secants even outside the set where every mask is differentiable. -/
theorem frost_eval {F : ℝ → UnitTorusOperator} {U : UnitTorusOperator}
    (hσ : 0 < σ) (hp : HasDerivAt F U r)
    {t : ℝ} (ht : 0 < t/512) (p : UnitTorus × UnitTorus) {Z : ℝ}
    (hg : ∀ᶠ u in 𝓝[>] (0:ℝ),
      ‖physicalHeatSmoothedKernel ht (u⁻¹ • (F (shiftBy r σ u) - F r)) p‖ ≤ Z) :
    ‖physicalHeatSmoothedKernel ht U p‖ ≤ Z*σ := by
  have hc : HasDerivAt (shiftBy r σ) σ⁻¹ 0 := by
    simpa only [shiftBy,one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const σ⁻¹).const_add r)
  have he : HasDerivAt (fun h => F (shiftBy r σ h)) (σ⁻¹ • U) 0 :=
    (show HasDerivAt F U (shiftBy r σ 0) by simpa [shiftBy] using hp).scomp _ hc
  have hh := (hasDerivAt_iff_tendsto_slope.mp he).mono_left (nhdsGT_le_nhdsNE 0)
  have h₀ : ‖physicalHeatSmoothedKernel ht (σ⁻¹ • U) p‖ ≤ Z := by
    have hu : Continuous (fun V : UnitTorusOperator => ‖physicalHeatSmoothedKernel ht V p‖) := by
      unfold physicalHeatSmoothedKernel
      exact Continuous.norm (continuous_const.inner (continuous_id.clm_apply continuous_const))
    refine le_of_tendsto ((hu.tendsto _).comp hh) ?_
    filter_upwards [hg] with u hu
    simpa only [Function.comp_apply,slope_def_module,sub_zero,shiftBy,zero_mul,add_zero] using hu
  rw [physicalHeatSmoothedKernel,ContinuousLinearMap.smul_apply,←Complex.coe_smul,
    inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_pos hσ,
    inv_mul_le_iff₀ hσ,mul_comm σ] at h₀
  exact h₀

theorem ReplayWindow.frost_derivative (h : g.ReplayWindow J d) (p₀ : g.Shot y)
    (hy : -M ≤ y) (ht : radiusTime y ≤ 1) (hπ : 2*Real.pi*Real.sqrt (radiusTime y) ≤ 1)
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N) (hj : 800 < J)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hσ : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase (g.grid.firstFace y) (b u)) (radiusTime y) a z) (Q z) r)
    {D' η L₀ κ₀ : ℝ} (hb : Meter.ReplayRate (β/2) heatCost D' η) (hB : D' ≤ h.X)
    (hk : ∀ {w t : ℝ}, 0 < w → w ≤ 1 → w^2 = t →
      ∀ (hr : 0 < t/512) {T : UnitTorusOperator} {C : ℝ}, Rapid T w C (η/2) → 0 ≤ C →
      ∀ p q : UnitTorus, ‖physicalHeatSmoothedKernel hr T (p,q)‖ ≤
        L₀*C/t * Real.exp (-κ₀*(dist p q/w))) :
    let V := Meter.moved (g.gridPhase (g.grid.firstFace y) (b r))
      (radiusTime y) a Q (kinetic (b r))
    ∀ᵐ z ∂law₀, ‖V z‖ ≤ Real.sqrt (radiusTime y)^6*h.X^8*σ ∧
      ∀ (ht : 0 < radiusTime y/512) (x y' : UnitTorus),
        ‖physicalHeatSmoothedKernel ht (V z) (x,y')‖ ≤ L₀*h.X^8/radiusTime y *
          Real.exp (-κ₀*(dist x y'/Real.sqrt (radiusTime y)))*σ := by
  intro V
  have hx := hs _ (Ioo_subset_Icc_self hr)
  have hc := h.frost_chord p₀ hy ht hπ hf hr hN hj hs hx hσ hL hd hl hm hb hB
  have ht' : 0 < radiusTime y := by unfold radiusTime; positivity
  have hu : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have hf' {k₀ : Coordinates.Kinetic} (h₀ : ‖k₀‖ ≤ β/1024) :=
    hu.mono fun u h => (p₀.gap_prefix g (hf.domain u h) (hs u h) h₀).origin
  have he : τ (-y) = radiusTime y := by rw [RealAxis.HeatSymbol.time,neg_neg]; rfl
  filter_upwards [hp] with z hz
  let F := fun u => Meter.reaction (g.gridPhase (g.grid.firstFace y) (b u))
    (radiusTime y) (kinetic (b r)) z
  have hg : HasDerivAt F (V z) r := by
    refine Meter.restart_tangent
      (A:=fun u => (g.gridPhase (g.grid.firstFace y) (b u)).A z)
      (S:=F) (U:=Meter.screen (radiusTime y) a)
      (V:=Meter.screen (radiusTime y) (kinetic (b r))) ?_ ?_ hz
    · have h₀ := hf' (k₀:=a) (ha.trans (by linarith only [q.beta]))
      rw [he] at h₀
      exact h₀.mono fun _ h => (h.solve z).1
    have h₀ := hf' hx
    rw [he] at h₀
    exact h₀.mono fun _ h => (h.solve z).1
  refine ⟨raw_speed hσ hg (hc.mono fun _ hu => (hu z).1),?_⟩
  intro ht₀ x y'
  refine frost_eval hσ hg _ _ ?_
  filter_upwards [hc] with u hu
  exact hk (Real.sqrt_pos.mpr ht') (Real.sqrt_le_one.mpr ht)
    (Real.sq_sqrt ht'.le) ht₀ (hu z).2 (by positivity) x y'

end Gauge
end Critical.Shield.Method.Vary

