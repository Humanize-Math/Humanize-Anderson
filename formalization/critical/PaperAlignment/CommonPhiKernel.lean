import PaperAlignment.CommonPhiStage
import PaperAlignment.CommonPhiPrice
import PaperAlignment.CommonPhiEvolution
import PaperAlignment.CommonPrescribedStrip
import PaperAlignment.CommonPhiTransfer

/-! Compactly supported physical kernel, with identical Fourier
coefficients to the Gaussian-shift realization. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}

open Symbol
open private unitCharacter_eq_conj_mode from Critical.MaskSymbolKernel
variable (hG : matrixCube G (1/8)) (ht : 0 < t) (hn : 0 < n)

def kernel (G : KineticMatrix) (t n : ℝ) (z : UnitTorus × UnitTorus) :=
  density G (t/n^2) (z.2-z.1) * (radial t (z.2-z.1):ℂ)

include hG ht hn in
theorem kernel_continuous : Continuous (kernel G t n) :=
  ((density_continuous hG (heatTime ht hn)).comp (continuous_snd.sub continuous_fst)).mul
    (Complex.continuous_ofReal.comp ((radial_continuous t).comp
      (continuous_snd.sub continuous_fst)))

include hG ht hn in
theorem kernel_bound (z : UnitTorus × UnitTorus) :
    ‖kernel G t n z‖ ≤ ∑' k, ‖symbol G (t/n^2) k‖ := by
  rw [kernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg (radial_range _ _).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (radial_range _ _).2).trans
    (Symbol.kernel_norm_le (summable hG (heatTime ht hn)) _)

def integralOperator : UnitTorusOperator :=
  boundedIntegralKernelOperator (kernel_continuous hG ht hn).measurable
    (tsum_nonneg fun k => norm_nonneg _) (kernel_bound hG ht hn)

theorem kernel_mode (k : Grid 4) (x : UnitTorus) :
    (∫ y : UnitTorus, kernel G t n (x,y) * torusOperatorModeFn 1 k y) =
      coefficient hG ht hn k * torusOperatorModeFn 1 k x := by
  let f : C(UnitTorus,ℂ) := ⟨fun z => (radial t z:ℂ)*torusFourierMonomial (L:=1) k z,
    (Complex.continuous_ofReal.comp (radial_continuous t)).mul
      (torusFourierMonomial (L:=1) k).continuous⟩
  have he : (∫ z, density G (t/n^2) z * f z) = coefficient hG ht hn k := by
    rw [transfer hG (heatTime ht hn) f]
    simp only [f,ContinuousMap.coe_mk,projected_mode,radial_neg]
    rfl
  rw [← he,← integral_mul_const,← integral_sub_right_eq_self
    (fun z => density G (t/n^2) z * f z * torusOperatorModeFn 1 k x) x]
  apply integral_congr_ae
  filter_upwards with y
  have ha : torusFourierMonomial (L:=1) k (y-x) * torusOperatorModeFn 1 k x =
      torusOperatorModeFn 1 k y := by
    rw [show torusFourierMonomial (L:=1) k (y-x) = torusOperatorModeFn 1 k (y-x) by
      simp [torusFourierMonomial,torusOperatorModeFn],torusOperatorModeFn_sub]
    rw [mul_assoc,unitCharacter_eq_conj_mode,Complex.conj_mul',Symbol.unitKernelMode_norm]
    norm_num
  simp only [kernel,f,ContinuousMap.coe_mk,mul_assoc,ha]

#print axioms kernel_mode
end Critical.Shield.Prescribed.Phi
end

/-! Compact support of the actual integral operator gives the
localized action needed at every level of the screened evolution. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiSpreadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}

variable (hG : matrixCube G (1/8)) (ht : 0 < t) (hn : 0 < n)

theorem realization : operator hG ht hn = integralOperator hG ht hn := by
  let e := torusOperatorFourierBasis 1
  let T := integralOperator hG ht hn
  let V := operator hG ht hn
  let a := coefficient hG ht hn
  have hT (j : Grid 4) : T (e j) = a j • e j := by
    apply Lp.ext
    have hT' : ⇑(T (e j)) =ᵐ[(volume : Measure UnitTorus)]
        boundedIntegralKernelFn volume (kernel G t n) (e j) :=
      boundedIntegralKernelOperator_coe _ _ _ _
    have he : ⇑(e j) =ᵐ[(volume : Measure UnitTorus)] torusOperatorModeFn 1 j := by
      rw [show e j = torusOperatorMode 1 j from torusOperatorFourierBasis_apply j]
      exact torusOperatorMode_coe j
    filter_upwards [hT', Lp.coeFn_smul (a j) (e j), he] with x hx h2 h3
    rw [hx,h2,Pi.smul_apply,smul_eq_mul,h3]
    unfold boundedIntegralKernelFn
    refine (integral_congr_ae ?_).trans (kernel_mode hG ht hn j x)
    filter_upwards [he] with y hy
    rw [hy]
  have hV (j : Grid 4) : V (e j) = (a j) • e j := by
    apply e.repr.injective
    ext k
    change (torusOperatorFourierBasis 1).repr (operator hG ht hn (e j)) k = _
    rw [operator,torusFourierMultiplier_repr,map_smul]
    change a k * e.repr (e j) k = (a j) * e.repr (e j) k
    by_cases hkj : k = j
    · rw [hkj]
    rw [show e.repr (e j) k = 0 by rw [HilbertBasis.repr_self,lp.coeFn_single,
      Pi.single_apply,if_neg hkj],mul_zero,mul_zero]
  change V = T
  ext f : 1
  apply ((e.hasSum_repr f).mapL V).unique
  convert (e.hasSum_repr f).mapL T using 1
  funext k
  simp only [map_smul,hV,hT]

def spread {S E : Set UnitTorus} (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hs : ∀ x ∉ E, ∀ y ∈ S, Real.sqrt t/10 ≤ dist x y) :
    Screen.Spread (operator hG ht hn) S E where
  N := kernel G t n
  B := ∑' k, ‖symbol G (t/n^2) k‖
  measurable := (kernel_continuous hG ht hn).measurable
  nonneg := tsum_nonneg fun k => norm_nonneg _
  bounded := kernel_bound hG ht hn
  operator := realization hG ht hn
  small := hS
  large := hE
  support x hx y hy := by
    have hd : Real.sqrt t/10 ≤ dist (y-x) 0 := by
      rw [dist_zero_right,← dist_eq_norm,dist_comm]
      exact hs _ hx _ hy
    rw [kernel,radial_support ht _ hd,Complex.ofReal_zero,mul_zero]

#print axioms realization
#print axioms spread
end Critical.Shield.Prescribed.Phi
end

/-! Spectral lower bounds for the anisotropic evolution on a given
mesh. The sole operator input after initialization is the IMS geometry
with the actual masks. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}

open Screen
variable {Z : Type} [MeasurableSpace Z] {β τ N : ℝ} {s : Setup β}
  (f : Rule Z) (r : Mesh s N τ) (hG : matrixCube G (1/8)) (hn : 0 < n)
  (d : Sample Z) (z : Z)

def Geometry : Prop :=
  ∀ j < r.k, Nonempty (Boxes (change f r hG hn d z j) (matrixHeat G hG)
    (form ((stage f r hG hn d j).A z)) (10*s.δ))

theorem close_on_mesh (hp : Price s n) (i : ℕ) (hi : i < r.k) :
    close hG (change f r hG hn d z i) (10*s.δ) := by
  have hh := massive_norm hG (r.pos (i+1)) (r.unit (i+1) hi) hn
  have hv := hh.trans (add_le_add (div_le_div_of_nonneg_right
    (r.unit (i+1) hi) (sq_nonneg _)) le_rfl)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by norm_num : (0:ℝ) ≤ 16)).trans hp

private theorem kinetic (hp : Principal d.ref) (u : UnitTorusDomain) :
    3/4*(⟪bareDomainOperator 1 u,(u:UnitTorusL2)⟫_ℂ).re -
      ‖d.V z‖*‖(u:UnitTorusL2)‖^2 ≤ form (d.A z) u := by
  let V := d.V z
  have hv : |(⟪V u,(u:UnitTorusL2)⟫_ℂ).re| ≤ ‖V‖*‖(u:UnitTorusL2)‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (V u) (u:UnitTorusL2)).trans ?_)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _)
  rw [form,Sample.apply,inner_add_left,Complex.add_re,sub_eq_add_neg]
  exact add_le_add (hp u) (abs_le.mp hv).1

theorem initial (hp : Principal d.ref) (hc : τ*‖d.V z‖ ≤ 1/8) :
    Lower (matrixHeat G hG) (form (d.A z)) (r.t 0) (3*(10*s.δ)) := by
  rw [r.start]
  intro u
  have ht := (r.pos 0).trans_eq r.start
  have hv : ‖d.V z‖ ≤ (1/8)/τ :=
    (le_div_iff₀ ht).mpr ((mul_comm _ _).trans_le hc)
  have he : 3*(10*s.δ)/τ ≤ (1/2)/τ - (1/8)/τ := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [s.small]) ht.le
  refine (mul_le_mul_of_nonneg_right he (Screen.mass_nn _)).trans ?_
  unfold Screen.level Screen.mass
  have hu : ∀ j, (matrixHeat G hG).ω j ≤ 3/2*massiveFrequency 1 j := hG.upper
  linarith only [Screen.initial_free ht hu u,kinetic d z hp u,
    mul_le_mul_of_nonneg_right hv (sq_nonneg ‖(u:UnitTorusL2)‖)]

def evolution (hp : Principal d.ref) (hc : τ*‖d.V z‖ ≤ 1/8)
    (hg : s.Good N n) (hv : Price s n) (hb : Geometry f r hG hn d z) :
    Evolution hG (fun i => form ((stage f r hG hn d i).A z)) r.t (10*s.δ) r.k where
  L := ‖d.V z‖
  hd := mul_pos (by norm_num) s.pos
  small := by linarith only [s.small]
  ht := r.pos
  initial := initial r hG d z hp hc
  kinetic u := by
    change _ - _ * ‖(u:UnitTorusL2)‖^2 ≤ form (d.A z) u
    linarith only [kinetic d z hp u,Screen.bare_nonneg u]
  change := change f r hG hn d z
  close := close_on_mesh f r hG hn d z hv
  times := r.drift
  update i _ := full_form f r hG hn d z i
  split i hi hl := by
    let b := (hb i hi).some
    exact b.split (r.pos _) (mul_pos (by norm_num) s.pos) hl (fun j =>
      spread hG (r.pos (i+1)) hn (b.core_meas j) (b.enlarged_meas j) (b.separation j))
  earlier i hi := by
    have hh (j) (hj : j ≤ i) : r.t (j+1) ≤ 2*r.t j :=
      (r.drift j (hj.trans_lt hi)).2.trans (mul_le_mul_of_nonneg_right
        (by linarith only [s.small]) (r.pos j).le)
    have h₀ : ‖d.V z‖*r.t 0 ≤ 1/8 := by rw [r.start,mul_comm];exact hc
    exact Screen.Radii.earlier_sq (r.pos (i+1)) hh (mul_pos (by norm_num) s.pos)
      (norm_nonneg _) h₀ (heatTime (r.pos (i+1)) hn).le hn
      hg.2.1.2.1 hg.2.1.2.2 le_rfl

#print axioms evolution
end Critical.Shield.Prescribed.Phi
end

/-! The prescribed physical recursion and its remaining geometric input. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact Alarm
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P

namespace Allowed
variable (h : Allowed a L x) (hₐ : matrixCube Gₐ (1/8))

def phiStrip : Course (Space Ω) m :=
  let α := matrixHeat Gₐ hₐ
  let f := m.rawRule W a.grid α ⌊n⌋₊
  ⟨h.data.i,h.data.i.y*Real.sqrt Gₐ.det/L-1,n,_,a.grid,α,
    Phi.stage f a.grid hₐ a.rolling_good.2.1.1 h.base⟩

def phiGeometry (z : Space Ω) : Prop :=
  Phi.Geometry (m.rawRule W a.grid (matrixHeat Gₐ hₐ) ⌊n⌋₊)
    a.grid hₐ a.rolling_good.2.1.1 h.base z

theorem phi_formula (z : Space Ω) (j : ℕ) :
    let p := h.phiStrip hₐ
    let T := Phi.operator hₐ (a.grid.pos (j+1)) a.rolling_good.2.1.1
    let u := (m.rawRule W a.grid (matrixHeat Gₐ hₐ) ⌊n⌋₊).m j (p.pre j) z
    (p.pre j).ref = h.base.ref ∧
    (p.pre (j+1)).V z = (p.pre j).V z + Screen.correction q.setup.M (a.grid.t (j+1))
      T (Screen.multiplication u) :=
  ⟨Phi.principal (m.rawRule W a.grid (matrixHeat Gₐ hₐ) ⌊n⌋₊) a.grid hₐ
      a.rolling_good.2.1.1 h.base j,rfl⟩

theorem phi_gap (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ n in atTop, ∀ {B L : ℝ} {a : Gauge W φ m B n} {x : State}
       (h : Allowed a L x) {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8))
       (z : Space Ω), h.phiGeometry hₐ z →
      ∀ j ≤ a.grid.k, ∀ t, a.grid.t j ≤ t → t ≤ (1+10*q.setup.δ/2)*a.grid.t j →
      Screen.Lower (matrixHeat Gₐ hₐ) (Screen.form (((h.phiStrip hₐ).pre j).A z)) t
        (10*q.setup.δ) := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp (Phi.sufficient q.setup)
  filter_upwards [eventually_ge_atTop (D+1)] with n hn
  intro B L a x h Gₐ hₐ z hz j hj t ht hu
  let f := m.rawRule W a.grid (matrixHeat Gₐ hₐ) ⌊n⌋₊
  have hp := hD (⌊n⌋₊:ℝ) (by linarith only [hn,Nat.lt_floor_add_one n])
  let e := Phi.evolution f a.grid hₐ a.rolling_good.2.1.1 h.base z h.standard
    (h.bounded_input z) a.rolling_good hp hz
  exact e.at_radius hj ht hu

#print axioms phi_formula
#print axioms phi_gap
end Allowed
end Critical.Shield.Prescribed
