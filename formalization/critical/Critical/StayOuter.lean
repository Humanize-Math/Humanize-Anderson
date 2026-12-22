import Critical.RecordContour
import Critical.RecordShift
import Critical.StayRate

/-!
# The two physical correctors outside the microscopic mass box

The noise is multiplied on the original sample space. We use the
matrix heat operator at time ε²L and form both correctors with the
same short Green operator. The estimates below only concern the
separate terms left after the two cancellations.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass Readout MeasureTheory Filter Topology Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 140000

abbrev oneMode := torusOperatorMode 1 (0 : Grid 4)

/-- Continuous representative of the test and preservation of the
Fourier domain by multiplication by that representative. -/
structure Probe (f : UnitTorusL2) where
  ψ : FieldSample
  repr : torusMultiplication ψ oneMode = f
  mem : f ∈ UnitTorusDomain
  regular : ∀ u : UnitTorusDomain, torusMultiplication ψ (u:UnitTorusL2) ∈ UnitTorusDomain

def Probe.mul {f : UnitTorusL2} (b : Probe f) (u : UnitTorusDomain) : UnitTorusDomain :=
  ⟨torusMultiplication b.ψ u,b.regular u⟩

private theorem comm (x y : FieldSample) (u : UnitTorusL2) :
    torusMultiplication x (torusMultiplication y u) =
      torusMultiplication y (torusMultiplication x u) := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe x (torusMultiplication y u),
    torusMultiplication_coe y (torusMultiplication x u),
    torusMultiplication_coe x u,torusMultiplication_coe y u] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

structure Setup (Ω : Type*) where
  i : Cutoff
  G : KineticMatrix
  cube : matrixCube G (1/8)
  field : Ω → FieldSample

variable {Ω : Type*} {f : UnitTorusL2}

namespace Setup
variable (a : Setup Ω)

def g := coupling a.i.strength a.i.ε

theorem positive : 0 < a.g :=
  div_pos a.i.coupling_pos (Real.sqrt_pos.mpr a.i.length_pos)

def D := (matrixKinetic a.G a.cube).D

def X (y : Ω) : Operator := torusMultiplication (a.field y)

def heat : Operator :=
  torusFourierMultiplier (fun k => (freeHeatSymbol (a.i.ε^2*a.i.length)
    (matrixSymbol a.G k) : ℂ)) zero_le_one fun k => by
      rw [Complex.norm_real,Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le]
      exact freeHeatSymbol_le_one (mul_nonneg (sq_nonneg _) a.i.length_pos.le)
        ((matrixHeat a.G a.cube).pos k).le

def K (u : UnitTorusL2) : UnitTorusDomain :=
  ⟨(matrixKinetic a.G a.cube).G (u - a.heat u),
    (matrixKinetic a.G a.cube).inv.inDomain _⟩

theorem DK (u : UnitTorusL2) : a.D (a.K u) = u - a.heat u :=
  (matrixKinetic a.G a.cube).inv.apply_inverse _

theorem K_repr (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (a.K u : UnitTorusL2) k =
      (cutoffGreenSymbol (a.i.ε^2*a.i.length) (matrixSymbol a.G k) : ℂ) *
        (torusOperatorFourierBasis 1).repr u k := by
  have h := congrArg (fun v => (torusOperatorFourierBasis 1).repr v k) (a.DK u)
  simp only [D,matrixKinetic_repr,map_sub,lp.coeFn_sub,Pi.sub_apply,heat,
    torusFourierMultiplier_repr] at h
  have hp : matrixSymbol a.G k ≠ 0 := ((matrixHeat a.G a.cube).pos k).ne'
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp)
  rw [h,← mul_assoc,← Complex.ofReal_mul,cutoffGreenSymbol,mul_div_cancel₀ _ hp,
    Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]

def v (y : Ω) := a.K (a.X y oneMode)

/-- Spatial average of the contraction, followed by expectation. -/
def contraction [MeasurableSpace Ω] (μ : Measure Ω) :=
  ∫ y, (⟪oneMode,a.X y (a.v y)⟫_ℂ).re ∂μ

def centered (I : ℝ) (y : Ω) := a.X y (a.v y) - (I:ℂ) • oneMode
def w (I : ℝ) (y : Ω) := a.K (a.centered I y)

variable (b : Probe f) (I : ℝ)

def trial (y : Ω) : UnitTorusDomain :=
  ⟨f,b.mem⟩ + (a.g:ℂ) • b.mul (a.v y) + (a.g:ℂ)^2 • b.mul (a.w I y)

theorem trial_eq (y : Ω) :
    (a.trial b I y : UnitTorusL2) =
      torusMultiplication b.ψ (oneMode + (a.g:ℂ) • (a.v y:UnitTorusL2) +
        (a.g:ℂ)^2 • (a.w I y:UnitTorusL2)) := by
  rw [map_add,map_add,b.repr,map_smul,map_smul]
  rfl

def bracket (u : UnitTorusDomain) : UnitTorusL2 :=
  a.D (b.mul u) - torusMultiplication b.ψ (a.D u)

/-- First cancellation. Only the heat remainder and the derivative
falling on the test remain at linear order. -/
theorem first (y : Ω) :
    a.D (b.mul (a.v y)) - a.X y f =
    a.bracket b (a.v y) - torusMultiplication b.ψ (a.heat (a.X y oneMode)) := by
  have he : torusMultiplication b.ψ (a.X y oneMode) = a.X y f :=
    (comm b.ψ (a.field y) oneMode).trans (congrArg (a.X y) b.repr)
  rw [bracket,show a.D (a.v y) = _ from a.DK _,map_sub,he]
  abel

/-- Second cancellation. Centering the quadratic term contributes
precisely the deterministic mass I. -/
theorem second (y : Ω) :
    a.D (b.mul (a.w I y)) + (I:ℂ) • f - a.X y (b.mul (a.v y)) =
    a.bracket b (a.w I y) - torusMultiplication b.ψ (a.heat (a.centered I y)) := by
  have he : torusMultiplication b.ψ (a.X y (a.v y)) = a.X y (b.mul (a.v y)) :=
    comm b.ψ (a.field y) _
  have hs : torusMultiplication b.ψ (a.centered I y) =
      a.X y (b.mul (a.v y)) - (I:ℂ) • f := by
    rw [centered,map_sub,he,map_smul,b.repr]
  rw [bracket,show a.D (a.w I y) = _ from a.DK _,map_sub,hs]
  abel

def residual (c ω : ℝ) (y : Ω) :=
  let p := a.trial b I y
  a.D p + ((c-1:ℝ):ℂ) • (p:UnitTorusL2) - (a.g:ℂ) • a.X y p - (ω:ℂ) • (p:UnitTorusL2)

def rest (y : Ω) :=
  ((a.D ⟨f,b.mem⟩ + (a.g:ℂ) • a.bracket b (a.v y)) +
    ((a.g:ℂ)^2 • a.bracket b (a.w I y) -
      (a.g:ℂ) • torusMultiplication b.ψ (a.heat (a.X y oneMode)))) +
  ((((a.g:ℂ)^3 * (I:ℂ)) • (b.mul (a.v y):UnitTorusL2) -
      (a.g:ℂ)^2 • torusMultiplication b.ψ (a.heat (a.centered I y))) +
    (((a.g:ℂ)^4 * (I:ℂ)) • (b.mul (a.w I y):UnitTorusL2) -
      (a.g:ℂ)^3 • a.X y (b.mul (a.w I y))))

theorem cancellations (c : ℝ) (y : Ω) :
    a.residual b I c (c-1-a.g^2*I) y = a.rest b I y := by
  have h₁ := a.first b y
  have h₂ := a.second b I y
  have he : a.D (b.mul (a.v y)) =
      a.bracket b (a.v y) - torusMultiplication b.ψ (a.heat (a.X y oneMode)) + a.X y f :=
    sub_eq_iff_eq_add.mp h₁
  have hs : a.D (b.mul (a.w I y)) =
      a.bracket b (a.w I y) - torusMultiplication b.ψ (a.heat (a.centered I y)) +
        a.X y (b.mul (a.v y)) - (I:ℂ) • f :=
    eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add.mp h₂)
  simp only [residual,trial,rest,map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,
    he,hs,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]
  module

end Setup

variable [MeasurableSpace Ω]

/-- A second moment bound for an individual vector term. -/
structure Moment (μ : Measure Ω) (B : ℝ) (x : Ω → UnitTorusL2) : Prop where
  mem : MemLp x 2 μ
  bound : (∫ y, ‖x y‖^2 ∂μ) ≤ B

namespace Moment
variable {μ : Measure Ω} {B : ℝ} {x z : Ω → UnitTorusL2}

theorem integrable (h : Moment μ B x) : Integrable (fun y => ‖x y‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm h.mem.1).mp h.mem

private theorem pair (h : Moment μ B x) (k : Moment μ B z) {w : Ω → UnitTorusL2}
    (hm : MemLp w 2 μ) (hw : ∀ y, ‖w y‖ ≤ ‖x y‖ + ‖z y‖) : Moment μ (4*B) w := by
  refine ⟨hm,?_⟩
  have hh : ∀ y, ‖w y‖^2 ≤ 2*(‖x y‖^2 + ‖z y‖^2) := by
    intro y
    refine (pow_le_pow_left₀ (norm_nonneg _) (hw y) 2).trans ?_
    nlinarith only [sq_nonneg (‖x y‖-‖z y‖)]
  refine (integral_mono ((memLp_two_iff_integrable_sq_norm hm.1).mp hm)
    ((h.integrable.add k.integrable).const_mul 2) hh).trans ?_
  rw [integral_const_mul,integral_add' h.integrable k.integrable]
  linarith only [h.bound,k.bound]

theorem add (h : Moment μ B x) (k : Moment μ B z) :
    Moment μ (4*B) (fun y => x y + z y) :=
  h.pair k (h.mem.add k.mem) (fun _ => norm_add_le _ _)

theorem sub (h : Moment μ B x) (k : Moment μ B z) :
    Moment μ (4*B) (fun y => x y - z y) :=
  h.pair k (h.mem.sub k.mem) (fun _ => norm_sub_le _ _)

end Moment

namespace Setup
variable (a : Setup Ω) (b : Probe f) (μ : Measure Ω)

def costE (C : ℝ) := C*a.g^(7/4:ℝ)
def costD (C : ℝ) := C*a.g^(43/8:ℝ)/a.i.ε^4

/-- Input estimates on the individual smoothings, commutators and
remaining products. No estimate on the total residual is assumed. -/
structure Estimates (J C : ℝ) : Prop where
  cost : 0 ≤ C
  contraction_integrable : Integrable (fun y => (⟪oneMode,a.X y (a.v y)⟫_ℂ).re) μ
  contraction_bound : |a.contraction μ| ≤ J / a.i.ε^2
  linear : Moment μ (a.costE C) fun y => (a.g:ℂ) • (b.mul (a.v y):UnitTorusL2)
  quadratic : Moment μ (a.costE C) fun y =>
    (a.g:ℂ)^2 • (b.mul (a.w (a.contraction μ) y):UnitTorusL2)
  free : Moment μ (a.costD C) fun _ => a.D ⟨f,b.mem⟩
  comm₁ : Moment μ (a.costD C) fun y => (a.g:ℂ) • a.bracket b (a.v y)
  comm₂ : Moment μ (a.costD C) fun y =>
    (a.g:ℂ)^2 • a.bracket b (a.w (a.contraction μ) y)
  smooth₁ : Moment μ (a.costD C) fun y =>
    (a.g:ℂ) • torusMultiplication b.ψ (a.heat (a.X y oneMode))
  smooth₂ : Moment μ (a.costD C) fun y =>
    (a.g:ℂ)^2 • torusMultiplication b.ψ (a.heat (a.centered (a.contraction μ) y))
  cubic : Moment μ (a.costD C) fun y =>
    ((a.g:ℂ)^3 * (a.contraction μ:ℂ)) • (b.mul (a.v y):UnitTorusL2)
  quartic : Moment μ (a.costD C) fun y =>
    ((a.g:ℂ)^4 * (a.contraction μ:ℂ)) • (b.mul (a.w (a.contraction μ) y):UnitTorusL2)
  product : Moment μ (a.costD C) fun y =>
    (a.g:ℂ)^3 • a.X y (b.mul (a.w (a.contraction μ) y))

variable {a b μ} {J C : ℝ}

theorem Estimates.residual (h : a.Estimates b μ J C) (c : ℝ) :
    Moment μ (a.costD (64*C))
      (a.residual b (a.contraction μ) c (c-1-a.g^2*a.contraction μ)) := by
  rw [show a.residual b (a.contraction μ) c (c-1-a.g^2*a.contraction μ) =
    a.rest b (a.contraction μ) from funext (a.cancellations b (a.contraction μ) c),
    show a.costD (64*C) = 4*(4*(4*a.costD C)) by unfold costD; ring]
  exact ((h.free.add h.comm₁).add (h.comm₂.sub h.smooth₁)).add
    ((h.cubic.sub h.smooth₂).add (h.quartic.sub h.product))

theorem Estimates.corrector (h : a.Estimates b μ J C) :
    Integrable (fun y => ‖f - (a.trial b (a.contraction μ) y:UnitTorusL2)‖^2) μ ∧
      (∫ y, ‖f - (a.trial b (a.contraction μ) y:UnitTorusL2)‖^2 ∂μ) ≤ a.costE (64*C) := by
  have he := h.linear.add h.quadratic
  have ht (y : Ω) : ‖f - (a.trial b (a.contraction μ) y:UnitTorusL2)‖ =
      ‖(a.g:ℂ) • (b.mul (a.v y):UnitTorusL2) +
        (a.g:ℂ)^2 • (b.mul (a.w (a.contraction μ) y):UnitTorusL2)‖ := by
    rw [norm_sub_rev]
    simp only [trial,Submodule.coe_add,Submodule.coe_smul_of_tower,add_assoc,add_sub_cancel_left]
  simp_rw [ht]
  refine ⟨he.integrable,he.bound.trans ?_⟩
  rw [show a.costE (64*C) = 64*a.costE C by unfold costE; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg h.cost (Real.rpow_nonneg a.positive.le _))

theorem Estimates.gap (h : a.Estimates b μ J C) {c : ℝ}
    (hm : (J+1)*a.g^2/a.i.ε^2 ≤ |c-1|) :
    2*(a.g^2/(2*a.i.ε^2)) ≤ |c-1-a.g^2*a.contraction μ| := by
  have hh : |a.g^2*a.contraction μ| ≤ a.g^2*(J/a.i.ε^2) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left h.contraction_bound (sq_nonneg _)
  have he : |c-1| ≤ |c-1-a.g^2*a.contraction μ| + |a.g^2*a.contraction μ| :=
    (sub_le_iff_le_add).mp (abs_sub_abs_le_abs_sub _ _)
  rw [show 2*(a.g^2/(2*a.i.ε^2)) =
    (J+1)*a.g^2/a.i.ε^2 - a.g^2*(J/a.i.ε^2) by ring]
  linarith only [hm,hh,he]

end Setup



/-- The factor-two clock corridor covers the actual critical window. -/
theorem terminal_corridor {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u, Record.Corridor i.length i := by
  have he := (Cutoff.tendsto_iff.mp
    (show Tendsto id (Cutoff.approach u) (Cutoff.approach u) from tendsto_id)).2
  have hL := Cutoff.length_tendsto (u := u)
  filter_upwards [hL.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop (2*(1-u))),
    hL.eventually (eventually_ge_atTop (4*(u+1))),
    he.eventually (Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one)]
      with i h₀ h₁ h₂ h₃
  change i.y - (i.length + 21/32 * Real.log i.length + u) ∈ Set.Ioo (-1:ℝ) 1 at h₃
  exact ⟨rfl,by linarith only [h₁,h₃.1,Real.log_nonneg h₀],
    by linarith only [h₀,h₂,h₃.2,Real.log_le_sub_one_of_pos i.length_pos]⟩

private theorem scale_gap {i : Cutoff} {N : ℝ} (h : Record.Corridor N i) :
    i.ε ≤ (coupling i.strength i.ε)^2 := by
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he : i.y = 2*Real.pi^2 * (g⁻¹)^2 := i.reciprocal
  have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
  have hu : (g⁻¹)^2 ≤ N := by
    linarith only [he,h.upper,le_mul_of_one_le_left (sq_nonneg (g⁻¹)) hp]
  have hl : N ≤ i.ε⁻¹ := by
    rw [← h.length]
    change Real.log (1/i.ε) ≤ _
    rw [one_div]
    linarith only [Real.log_le_sub_one_of_pos (inv_pos.mpr i.positive)]
  rw [inv_pow] at hu
  exact (inv_le_inv₀ (sq_pos_of_pos hg) i.positive).mp (hu.trans hl)

/-- The same small-coupling threshold works for all records in a
corridor, including records off the critical window. -/
private theorem rate (f : UnitTorusL2) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ i, Record.Corridor N i →
      let g := coupling i.strength i.ε
      let G := g^2/(2*i.ε^2)
      g^(5/4:ℝ)/g*boundaryGaussianFirstAbs +
        ((2*(64*C*g^(7/4:ℝ)) + 2*(64*C*g^(43/8:ℝ)/i.ε^4)/G^2)/g^(5/4:ℝ) +
          1/G*‖f‖^2) < δ := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp (physical_stay_rate f (64*C) hδ)
  filter_upwards [eventually_gt_atTop ((2*Real.pi/r)^2)] with N hN
  intro i hi
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have hs : 2*Real.pi/r < Real.sqrt i.length := by
    rw [hi.length]
    exact (Real.lt_sqrt (by positivity)).mpr hN
  have hgr : g < r := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr i.length_pos)).mpr
    rw [mul_comm]
    exact hi.strength.trans_lt ((div_lt_iff₀ hr).mp hs)
  have hin : g ∈ Metric.ball (0:ℝ) r ∩ Set.Ioi 0 :=
    ⟨by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hg] using hgr,hg⟩
  exact h hin i.ε _ _ i.positive (scale_gap hi) le_rfl le_rfl

variable {P : ProbabilityMeasure Ω} (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def scalar (i : Cutoff) : Setup Ω :=
  ⟨i,1,fun _ _ => by norm_num,φ.sample W i.ε⟩

def record {N L : ℝ} (p : Record.Point N L) : Setup Ω :=
  ⟨p.i,p.G,matrixCube_of_upper p.symm p.cube,φ.sample W p.i.ε⟩

theorem scalarD (i : Cutoff) :
    (scalar φ W i).D = torusFreeGenerator 1 := by
  rw [← show bareDomainOperator 1 = torusFreeGenerator 1 by simp [bareDomainOperator]]
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Setup.D,matrixKinetic_repr,bareDomainOperator_repr]
  rw [show (scalar φ W i).G = 1 from rfl,matrixSymbol_one]

theorem scalar_residual (i : Cutoff) (b : Probe f) (I c ω : ℝ) (y : Ω) :
    physicalResidual φ W i c ω ((scalar φ W i).trial b I y) y =
      (scalar φ W i).residual b I c ω y := by
  simp only [physicalResidual,fixedMassOperator_apply,Complex.ofReal_one,sub_self,
    zero_smul,add_zero,Setup.residual,scalarD]
  rfl

theorem record_residual {N L : ℝ} (p : Record.Point N L)
    (b : Probe f) (I ω : ℝ) (y : Ω) :
    RecordContour.residualAt p φ W ω ((record φ W p).trial b I y) y =
      (record φ W p).residual b I p.c ω y := by
  rw [RecordContour.residualAt,p.operator_apply]
  rfl

/-- Uniform in the physical mass, including both signs of c - 1. -/
theorem initial {u : ℝ} (f : UnitTorusL2) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in Cutoff.approach u, ∀ (b : Probe f) (J c : ℝ),
      (scalar φ W i).Estimates b (P : Measure Ω) J C →
      (J+1)*(coupling i.strength i.ε)^2/i.ε^2 ≤ |c-1| →
      InitialResidual φ W i c f δ := by
  filter_upwards [terminal_corridor (u := u),
    (Cutoff.length_tendsto (u := u)).eventually (rate f C hδ)] with i hi hr
  intro b J c h hm
  let a := scalar φ W i
  let I := a.contraction (P : Measure Ω)
  have hg := a.positive
  have he := i.positive
  refine ⟨a.g^(5/4:ℝ),c-1-a.g^2*I,a.g^2/(2*i.ε^2),a.costE (64*C),a.costD (64*C),
    a.trial b I,Real.rpow_pos_of_pos hg _,by positivity,h.gap hm,h.corrector,?_,hr i hi⟩
  simp only [a,scalar_residual]
  exact ⟨(h.residual c).integrable,(h.residual c).bound⟩

/-- Anisotropic analogue on the original sample, with the recorded
coupling and kinetic matrix and no resampling in the correctors. -/
theorem recorded (f : UnitTorusL2) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ {L : ℝ} (p : Record.Point N L) (b : Probe f) (J : ℝ),
      (record φ W p).Estimates b (P : Measure Ω) J C →
      (J+1)*p.g^2/p.i.ε^2 ≤ |p.c-1| → RecordResidual p φ W f δ := by
  filter_upwards [rate f C hδ] with N hr
  intro L p b J h hm
  let a := record φ W p
  let I := a.contraction (P : Measure Ω)
  have hg := a.positive
  have he := p.i.positive
  refine ⟨a.g^(5/4:ℝ),p.c-1-a.g^2*I,a.g^2/(2*p.i.ε^2),a.costE (64*C),a.costD (64*C),
    a.trial b I,Real.rpow_pos_of_pos hg _,by positivity,h.gap hm,h.corrector,?_,hr p.i p.size⟩
  simp only [a,record_residual]
  exact ⟨(h.residual p.c).integrable,(h.residual p.c).bound⟩


end Critical.Trajectory.FirstContact.Outer
