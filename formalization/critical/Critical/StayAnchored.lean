import Critical.StayWick
import Critical.StayBox

/-!
# Anchored second and fourth moments of the inner corrector

The centered dimensionless kernel is integrated against a fixed positive
reference measure on the two endpoints. This permits measures supported
on the diagonal. Heat on the two external legs is kept in the Fourier
test. For the connected kernel the three subtractions use independent
copies in the orders 1122, 1212 and 1221.
-/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S g c L D : ℝ} {a : Source Q d S}

namespace EndpointKernel

abbrev Edge := UnitTorus × UnitTorus
abbrev Two := Edge × Edge
abbrev Four := Two × Two

def leg (a : Source Q d S) (c : ℝ) (p q : Grid 4) (z : Edge) : ℂ :=
  ((pairWeight c S a.G p * pairWeight c S a.G q : ℝ):ℂ) *
    (conj (torusOperatorModeFn 1 p z.1) * torusOperatorModeFn 1 q z.2)

private theorem mode_cont (p : Grid 4) : Continuous (torusOperatorModeFn 1 p) := by
  convert (torusFourierMonomial (L := 1) p).continuous using 1
  funext z
  simp [torusOperatorModeFn,torusFourierMonomial]

private theorem conj_meas : Measurable (conj : ℂ → ℂ) :=
  Complex.continuous_conj.measurable

private theorem leg_meas (a : Source Q d S) (c : ℝ) (p q : Grid 4) :
    Measurable (leg a c p q) :=
  measurable_const.mul ((conj_meas.comp ((mode_cont p).measurable.comp measurable_fst)).mul
    ((mode_cont q).measurable.comp measurable_snd))

private theorem leg_norm (a : Source Q d S) (c : ℝ) (p q : Grid 4) (z : Edge) :
    ‖leg a c p q z‖ = pairWeight c S a.G p * pairWeight c S a.G q := by
  have hn (k : Grid 4) (x : UnitTorus) : ‖torusOperatorModeFn 1 k x‖ = 1 := by
    simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
  rw [leg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by unfold pairWeight; positivity),
    norm_mul,Complex.norm_conj,hn,hn,one_mul,mul_one]

def two (f h : Edge → ℂ) (z : Two) : ℂ := conj (f z.1) * h z.2

def four (f h r s : Edge → ℂ) (z : Four) : ℂ :=
  conj (f z.1.1*h z.1.2) * (r z.2.1*s z.2.2)

private theorem two_test (a : Source Q d S) (c : ℝ) (p q : Grid 4) :
    Measurable (two (leg a c p q) (leg a c p q)) := by
  have hm := leg_meas a c p q
  exact (conj_meas.comp (hm.comp measurable_fst)).mul (hm.comp measurable_snd)

private theorem four_test (a : Source Q d S) (c : ℝ) (k l i j : Grid 4) :
    Measurable (four (leg a c l i) (leg a c i k) (leg a c l j) (leg a c j k)) := by
  have hm (r s) := leg_meas a c r s
  exact (conj_meas.comp (((hm l i).comp (measurable_fst.comp measurable_fst)).mul
    ((hm i k).comp (measurable_snd.comp measurable_fst)))).mul
      (((hm l j).comp (measurable_fst.comp measurable_snd)).mul
        ((hm j k).comp (measurable_snd.comp measurable_snd)))

variable (ν : Measure Edge)

private theorem two_tensor [SFinite ν] (f h r s : Edge → ℂ) :
    (∫ z, two f h z * two r s z ∂ν.prod ν) =
    conj (∫ z, f z * r z ∂ν) * (∫ z, h z * s z ∂ν) := by
  rw [← integral_conj,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [two,map_mul]
  ring

private theorem four_tensor [SFinite ν] (f h r s u v w y : Edge → ℂ) :
    (∫ z, four f h r s z * four u v w y z ∂(ν.prod ν).prod (ν.prod ν)) =
    conj ((∫ z, f z * u z ∂ν) * (∫ z, h z * v z ∂ν)) *
      ((∫ z, r z * w z ∂ν) * (∫ z, s z * y z ∂ν)) := by
  rw [← integral_prod_mul (μ := ν) (ν := ν),← integral_prod_mul (μ := ν) (ν := ν),
    ← integral_conj,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [four,map_mul]
  ring

section Fubini

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ρ : Measure Y} [SFinite μ] [SFinite ρ]
  {m : Y → ℂ} {U : X → Y → ℂ} {H : ℝ}

private theorem swap (hm : Measurable m) (hb : ∀ y, ‖m y‖ ≤ H)
    (hu : Integrable (Function.uncurry U) (μ.prod ρ)) :
    (∫ x, ∫ y, m y * U x y ∂ρ ∂μ) = ∫ y, m y * (∫ x, U x y ∂μ) ∂ρ := by
  have hi : Integrable (Function.uncurry (fun x y => m y * U x y)) (μ.prod ρ) := by
    refine (hu.norm.const_mul H).mono'
      (((hm.comp measurable_snd).aestronglyMeasurable.mul hu.1)) ?_
    filter_upwards with z
    change ‖m z.2 * U z.1 z.2‖ ≤ H*‖U z.1 z.2‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb z.2) (norm_nonneg _)
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul]

omit [SFinite ρ] in
private theorem weighted {F : Y → ℂ} (hm : Measurable m)
    (hb : ∀ y, ‖m y‖ ≤ H) (hf : Integrable F ρ) :
    Integrable (fun y => m y * F y) ρ := by
  refine (hf.norm.const_mul H).mono' (hm.aestronglyMeasurable.mul hf.1)
    (.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)

omit [SFinite ρ] in
private theorem estimate {C : ℝ} {F : Y → ℂ} (hm : Measurable m)
    (hb : ∀ y, ‖m y‖ ≤ H) (hp : 0 ≤ H) (hf : Integrable F ρ)
    (hc : (∫ y, ‖F y‖ ∂ρ) ≤ C) :
    ‖∫ y, m y * F y ∂ρ‖ ≤ C*H := by
  have hi := weighted hm hb hf
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm (hf.norm.const_mul H) (fun y => ?_)).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  · rw [integral_const_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left hc hp

end Fubini

variable (Q : ProbabilityMeasure Ω) (V : Ω → Edge → ℂ)
local notation "μ" => (Q : Measure Ω)
local notation "ρ" => Measure.prod (Measure.prod ν ν) (Measure.prod ν ν)

def cov (z : Two) := ∫ x, two (V x) (V x) z ∂μ

def diagonal (x : Ω) := four (V x) (V x) (V x) (V x)
def direct (x : Ω × Ω) := four (V x.1) (V x.1) (V x.2) (V x.2)
def parallel (x : Ω × Ω) := four (V x.1) (V x.2) (V x.1) (V x.2)
def reversePair (x : Ω × Ω) := four (V x.1) (V x.2) (V x.2) (V x.1)

def truncated (z : Four) : ℂ :=
  (∫ x, diagonal V x z ∂μ) - (∫ x, direct V x z ∂(μ).prod μ) -
    (∫ x, parallel V x z ∂(μ).prod μ) - (∫ x, reversePair V x z ∂(μ).prod μ)

/-- These are absolute integrability conditions for the unweighted
configuration space products, before using cancellation. -/
structure Regular : Prop where
  covariance : Integrable (Function.uncurry (fun x => two (V x) (V x))) ((μ).prod (ν.prod ν))
  raw : Integrable (Function.uncurry (diagonal V)) ((μ).prod ρ)
  own : Integrable (Function.uncurry (direct V)) (((μ).prod μ).prod ρ)
  first : Integrable (Function.uncurry (parallel V)) (((μ).prod μ).prod ρ)
  second : Integrable (Function.uncurry (reversePair V)) (((μ).prod μ).prod ρ)

end EndpointKernel

namespace EndpointKernel

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {ν : Measure Edge} [IsFiniteMeasure ν] {V : Ω → Edge → ℂ}

def mass (ν : Measure Edge) (V : Ω → Edge → ℂ) (x : Ω) : ℝ :=
  ∫ z, ‖V x z‖ ∂ν

private theorem int_conj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (h : Integrable f μ) : Integrable (fun x => conj (f x)) μ := by
  refine h.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h.1)
    (.of_forall fun x => ?_)
  rw [Complex.norm_conj]

private theorem tensor_four {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r s t u : X → Ω} (hr : Measurable r) (hs : Measurable s)
    (ht : Measurable t) (hu : Measurable u)
    (hm : Measurable (Function.uncurry V)) (hi : ∀ x, Integrable (V x) ν)
    (hc : Integrable (fun x => mass ν V (r x)*mass ν V (s x) *
      (mass ν V (t x)*mass ν V (u x))) μ) :
    Integrable (Function.uncurry (fun x => four (V (r x)) (V (s x)) (V (t x)) (V (u x))))
      (μ.prod ((ν.prod ν).prod (ν.prod ν))) := by
  have he {p : X → Ω} {q : Four → Edge} (hp : Measurable p) (hq : Measurable q) :
      Measurable (fun z : X × Four => V (p z.1) (q z.2)) :=
    hm.comp ((hp.comp measurable_fst).prodMk (hq.comp measurable_snd))
  have hf : Measurable (Function.uncurry
      (fun x => four (V (r x)) (V (s x)) (V (t x)) (V (u x)))) :=
    (Complex.continuous_conj.measurable.comp
      ((he hr (measurable_fst.comp measurable_fst)).mul
       (he hs (measurable_snd.comp measurable_fst)))).mul
      ((he ht (measurable_fst.comp measurable_snd)).mul
       (he hu (measurable_snd.comp measurable_snd)))
  refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨.of_forall fun x => ?_,?_⟩
  · exact (int_conj ((hi (r x)).mul_prod (hi (s x)))).mul_prod
      ((hi (t x)).mul_prod (hi (u x)))
  · convert hc using 1
    funext x
    simp only [Function.uncurry,four,norm_mul,Complex.norm_conj]
    rw [integral_prod_mul (fun p : Two => ‖V (r x) p.1‖ * ‖V (s x) p.2‖)
      (fun p : Two => ‖V (t x) p.1‖ * ‖V (u x) p.2‖),
      integral_prod_mul (fun z => ‖V (r x) z‖) (fun z => ‖V (s x) z‖),
      integral_prod_mul (fun z => ‖V (t x) z‖) (fun z => ‖V (u x) z‖),mass,mass,mass,mass]

theorem Regular.of_fourth (hm : Measurable (Function.uncurry V))
    (hi : ∀ x, Integrable (V x) ν)
    (h4 : Integrable (fun x => (mass ν V x)^4) (Q : Measure Ω)) :
    Regular ν Q V := by
  have h2 : Integrable (fun x => (mass ν V x)^2) (Q : Measure Ω) := by
    have hh : Measurable (mass ν V) :=
      (hm.norm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    refine ((integrable_const (1:ℝ)).add h4).mono'
      (hh.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (mass ν V x)^2 ≤ 1 + (mass ν V x)^4
    nlinarith only [sq_nonneg ((mass ν V x)^2-1),sq_nonneg (mass ν V x)]
  have he {q : Two → Edge} (hq : Measurable q) :
      Measurable (fun z : Ω × Two => V z.1 (q z.2)) :=
    hm.comp (measurable_fst.prodMk (hq.comp measurable_snd))
  have hf : Measurable (Function.uncurry (fun x => two (V x) (V x))) :=
    (Complex.continuous_conj.measurable.comp (he measurable_fst)).mul (he measurable_snd)
  refine ⟨(integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨.of_forall fun x =>
    (int_conj (hi x)).mul_prod (hi x),?_⟩,
    tensor_four measurable_id measurable_id measurable_id measurable_id hm hi ?_,
    tensor_four measurable_fst measurable_fst measurable_snd measurable_snd hm hi ?_,
    tensor_four measurable_fst measurable_snd measurable_fst measurable_snd hm hi ?_,
    tensor_four measurable_fst measurable_snd measurable_snd measurable_fst hm hi ?_⟩
  · convert h2 using 1
    funext x
    simp only [Function.uncurry,two,norm_mul,Complex.norm_conj]
    rw [integral_prod_mul (fun z => ‖V x z‖) (fun z => ‖V x z‖),sq,mass]
  · convert h4 using 1
    funext x
    ring
  all_goals
    convert h2.mul_prod h2 using 1
    funext x
    ring

end EndpointKernel

open EndpointKernel

/-- The density V is that of the centered, dimensionless kernel before
the two reserved external heat factors. Its spatial reference measure
can have a singular component. No frequency-dependent cost is assumed. -/
structure Anchored (a : Source Q d S) (g c L D : ℝ) : Prop where
  kernel : ∃ (ν : Measure Edge) (V : Ω → Edge → ℂ), IsFiniteMeasure ν ∧
    Measurable (Function.uncurry V) ∧ (∀ x, Integrable (V x) ν) ∧
    Integrable (fun x => (mass ν V x)^4) (Q : Measure Ω) ∧
    (∀ p q x, a.coeff p q x = ∫ y, leg a c p q y * V x y ∂ν) ∧
    (∫ z, ‖cov Q V z‖ ∂ν.prod ν) ≤ L*g^2*S^2 ∧
    (∫ z, ‖truncated Q V z‖ ∂(ν.prod ν).prod (ν.prod ν)) ≤ D*g^(63/16:ℝ)*S^6

namespace Anchored

local notation "μ" => (Q : Measure Ω)
local notation "w" => pairWeight c S a.G

theorem second (h : a.Anchored g c L D) (hs : 0 < S) (hc : 0 < c) (p q : Grid 4) :
    (∫ x, ‖a.coeff p q x‖^2 ∂μ) ≤ L*g^2*S^2* w p * w q := by
  obtain ⟨ν,V,hν,hmV,hiV,h4,hrepr,hcov,_⟩ := h.kernel
  letI : IsFiniteMeasure ν := hν
  have hi := EndpointKernel.Regular.of_fourth hmV hiV h4
  let m := two (leg a c p q) (leg a c p q)
  have hm := two_test a c p q
  have hp : 0 ≤ w p * w q := by unfold pairWeight; positivity
  have hb (z) : ‖m z‖ ≤ w p * w q := by
    unfold m
    rw [two,norm_mul,Complex.norm_conj,leg_norm,leg_norm]
    exact mul_le_of_le_one_left hp ((mul_le_of_le_one_left (Real.exp_pos _).le
      (pairWeight_le hc a.cube hs p)).trans (pairWeight_le hc a.cube hs q))
  have he : Complex.ofReal (∫ x, ‖a.coeff p q x‖^2 ∂μ) =
      ∫ z, m z * cov Q V z ∂ν.prod ν := by
    unfold m cov
    rw [← integral_complex_ofReal,← EndpointKernel.swap hm hb hi.covariance]
    apply integral_congr_ae
    filter_upwards with x
    rw [two_tensor,← hrepr,Complex.ofReal_pow]
    exact (Complex.conj_mul' _).symm
  have hf : Integrable (cov Q V) (ν.prod ν) := hi.covariance.integral_prod_right
  have hh := EndpointKernel.estimate hm hb hp hf hcov
  rw [← he,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)),
    ← mul_assoc] at hh
  exact hh

private theorem fourth_phase (hs : 0 < S) (hc : 0 < c) (k l i j : Grid 4) (z : Four) :
    ‖four (leg a c l i) (leg a c i k) (leg a c l j) (leg a c j k) z‖ ≤ w l * w i * w j := by
  have hn (p) : 0 ≤ w p := (Real.exp_pos _).le
  have hu (p q) : w p * w q ≤ 1 :=
    (mul_le_of_le_one_left (hn q) (pairWeight_le hc a.cube hs p)).trans
      (pairWeight_le hc a.cube hs q)
  simp only [four,norm_mul,Complex.norm_conj,leg_norm]
  exact mul_le_mul
    (mul_le_of_le_one_right (mul_nonneg (hn l) (hn i)) (hu i k))
    ((mul_le_of_le_one_left (mul_nonneg (hn j) (hn k)) (hu l j)).trans
      (mul_le_of_le_one_right (hn j) (pairWeight_le hc a.cube hs k)))
    (mul_nonneg (mul_nonneg (hn l) (hn j)) (mul_nonneg (hn j) (hn k)))
    (mul_nonneg (hn l) (hn i))

variable {ν : Measure Edge} [IsFiniteMeasure ν] {V : Ω → Edge → ℂ}
local notation "ρ" => Measure.prod (Measure.prod ν ν) (Measure.prod ν ν)

private theorem fourth_integral (hi : EndpointKernel.Regular ν Q V)
    {m : Four → ℂ} {H : ℝ} (hm : Measurable m) (hb : ∀ z, ‖m z‖ ≤ H) :
    (∫ z, m z * truncated Q V z ∂ρ) =
    (∫ x, ∫ z, m z * EndpointKernel.diagonal V x z ∂ρ ∂μ) -
    (∫ x, ∫ z, m z * direct V x z ∂ρ ∂(μ).prod μ) -
    (∫ x, ∫ z, m z * parallel V x z ∂ρ ∂(μ).prod μ) -
    (∫ x, ∫ z, m z * reversePair V x z ∂ρ ∂(μ).prod μ) := by
  have h₀ := EndpointKernel.weighted hm hb hi.raw.integral_prod_right
  have h₁ := EndpointKernel.weighted hm hb hi.own.integral_prod_right
  have h₂ := EndpointKernel.weighted hm hb hi.first.integral_prod_right
  have h₃ := EndpointKernel.weighted hm hb hi.second.integral_prod_right
  simp only [truncated,mul_sub]
  rw [EndpointKernel.swap hm hb hi.raw,EndpointKernel.swap hm hb hi.own,EndpointKernel.swap hm hb hi.first,
    EndpointKernel.swap hm hb hi.second]
  refine (integral_sub ((h₀.sub h₁).sub h₂) h₃).trans ?_
  refine congrArg₂ (· - ·) ((integral_sub (h₀.sub h₁) h₂).trans ?_) rfl
  exact congrArg₂ (· - ·) (integral_sub h₀ h₁) rfl

private theorem fourth_formula (hi : EndpointKernel.Regular ν Q V)
    (hrep : ∀ p q x, a.coeff p q x = ∫ y, leg a c p q y * V x y ∂ν)
    (hs : 0 < S) (hc : 0 < c) (k l i j : Grid 4) :
    a.connected k l i j = ∫ z, four (leg a c l i) (leg a c i k) (leg a c l j)
      (leg a c j k) z * truncated Q V z ∂ρ := by
  rw [fourth_integral hi (four_test a c k l i j) (fourth_phase hs hc k l i j)]
  simp only [EndpointKernel.diagonal,direct,parallel,reversePair,four_tensor,← hrep,connected,pair,cross]
  rw [← integral_conj]
  simp_rw [← integral_prod_mul]
  apply congrArg₂ (· - ·)
  · apply congrArg₂ (· - ·)
    · rfl
    · apply integral_congr_ae
      filter_upwards with x
      simp only [map_mul]
      ring
  · apply integral_congr_ae
    filter_upwards with x
    simp only [map_mul]
    ring

theorem cumulant (h : a.Anchored g c L D) (hs : 0 < S) (hc : 0 < c)
    (k : Grid 4) (_hk : k ∈ lowBox g) (l i j : Grid 4) :
    ‖a.connected k l i j‖ ≤ D*g^(63/16:ℝ)*S^6* w l * w i * w j := by
  obtain ⟨ν',V',hν,hmV,hiV,h4,hrep,_,hcost⟩ := h.kernel
  letI : IsFiniteMeasure ν' := hν
  have hi := EndpointKernel.Regular.of_fourth hmV hiV h4
  have hh : Integrable (truncated Q V') ((ν'.prod ν').prod (ν'.prod ν')) :=
    (((hi.raw.integral_prod_right.sub hi.own.integral_prod_right).sub
      hi.first.integral_prod_right).sub hi.second.integral_prod_right)
  rw [fourth_formula hi hrep hs hc]
  exact (EndpointKernel.estimate (four_test a c k l i j) (fourth_phase hs hc k l i j)
    (by unfold pairWeight; positivity) hh hcost).trans_eq (by ring)

end Anchored


end Critical.Stay.Source
