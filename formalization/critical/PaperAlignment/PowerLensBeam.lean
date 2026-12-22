import PaperAlignment.PowerLensMeasured
import Critical.AnnulusFreeAbsolute
import Critical.AnnulusFreeSlabs
noncomputable section
namespace Critical.Tangent.FreeSum
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensBeamFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

open Metric Seed Modes
local instance lensBeamVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


variable {n : ℕ} {N θ : ℝ}

structure Lens (v : View n N θ) where
  q : Weight.Aperture v.w v.old
  spacing : 1/(n:ℝ) ≤ q.σ*v.w

namespace Lens
variable {v : View n N θ} (ℒ : Lens v)
open Weight (Aperture)

def profile := ℒ.q.beam v.positive v.active v.spans v.small v.a (Aperture.factor ℒ.q.σ)

def outgoing := ℒ.q.outgoing v.positive v.active v.spans v.small v.a (Aperture.factor ℒ.q.σ)

theorem profile_cont (y : UnitTorus) : Continuous (ℒ.profile y) :=
  ℒ.q.beam_cont _ _ _ _ _ _ _

theorem profile_real (he : ∀ k, v.a.ω (-k) = v.a.ω k) (x y : UnitTorus) :
    conj (ℒ.profile x y) = ℒ.profile x y := ℒ.q.beam_real _ _ _ _ _ _ he x y

theorem profile_ae (y : UnitTorus) :
    ℒ.profile y =ᵐ[(volume : Measure UnitTorus)] ⇑(ℒ.outgoing y) :=
  ℒ.q.beam_ae _ _ _ _ _ _ _

theorem profile_square (y : UnitTorus) :
    (∫ u : UnitTorus, ‖ℒ.profile y u‖^2) ≤ View.columnMass*v.w^4 := by
  let hc := Aperture.factor_nonneg ℒ.q.σ ℒ.q.positive.le
  exact (ℒ.q.beam_square v.positive v.active v.spans v.small v.a hc y).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc (Aperture.toll_nonneg _))
      (Aperture.factor_bounds ℒ.q.positive).1 2) (by positivity))

def beam (x y : UnitTorus) (i : Cell n) :=
  ℒ.profile y (tile x i)

def coeff (x : UnitTorus) (y : UnitTorus × UnitTorus) :=
  Weight.pair v.w (ℒ.beam x y.1) (ℒ.beam x y.2)

def shifted (x : UnitTorus) (y z : UnitTorus × UnitTorus) :=
  Weight.pair v.w (ℒ.beam (x+z.1) y.1) (ℒ.beam (x+z.2) y.2)

variable [NeZero n] {C : ℝ}

theorem beam_control (x y : UnitTorus) :
    Weight.Controlled v.w (ℒ.beam x y) Weight.profile_bound.choose :=
  ℒ.q.beam_control _ _ _ _ _ ℒ.spacing x y

theorem beam_diff (x y z : UnitTorus) :
    Weight.Data ((1/(n:ℝ))^2/v.w^2) (ℒ.beam (x+z) y - ℒ.beam x y)
      (Weight.diff_columns.choose*(‖z‖/v.w)) :=
  ℒ.q.beam_diff _ _ _ _ _ ℒ.spacing x y z

open Weight in
theorem variation (x : UnitTorus) (y z : UnitTorus × UnitTorus) :
    Cost (ℒ.shifted x y z - ℒ.coeff x y)
      (profile_bound.choose * diff_columns.choose * ((‖z.1‖+‖z.2‖)/v.w)) := by
  let D := profile_bound.choose
  let A := diff_columns.choose
  have hd : 0 ≤ D := profile_bound.choose_spec.1
  have ha : 0 ≤ A := diff_columns.choose_spec.1
  have hw := v.positive
  have hs (b c : UnitTorus) : Controlled v.w (ℒ.beam b c) D :=
    ℒ.beam_control b c
  have hg (b c : UnitTorus) :
      Weight.Data ((1/(n:ℝ))^2/v.w^2) (ℒ.beam (x+b) c - ℒ.beam x c) (A*(‖b‖/v.w)) :=
    ℒ.beam_diff x c b
  have he : ℒ.shifted x y z - ℒ.coeff x y =
      pair v.w (ℒ.beam (x+z.1) y.1) (ℒ.beam (x+z.2) y.2 - ℒ.beam x y.2) +
      pair v.w (ℒ.beam (x+z.1) y.1 - ℒ.beam x y.1) (ℒ.beam x y.2) := by
    ext i
    simp only [shifted,coeff,pair,entry,Pi.sub_apply,Pi.add_apply,map_sub,Complex.mul_re,
      Complex.sub_re,Complex.sub_im]
    ring
  change Cost _ (D * A * _)
  rw [he,show D*A*((‖z.1‖+‖z.2‖)/v.w) =
    D*(A*(‖z.2‖/v.w)) + (A*(‖z.1‖/v.w))*D by ring]
  exact (product _ (hs _ _).size.bound (hg z.2 y.2).square).add
    (product _ (hg z.1 y.1).bound (hs _ _).size.square) (by positivity) (by positivity)

theorem variation_bound (x : UnitTorus) (y z : UnitTorus × UnitTorus)
    (hp : Displaces N θ C) (hz : ‖z.1‖+‖z.2‖ ≤ C*Real.log N/n) :
    Weight.Cost (ℒ.shifted x y z - ℒ.coeff x y) (allowance N θ*(N^θ)⁻¹) := by
  let B := Weight.profile_bound.choose * Weight.diff_columns.choose
  have hb : 0 ≤ B := mul_nonneg Weight.profile_bound.choose_spec.1 Weight.diff_columns.choose_spec.1
  have hw := v.positive
  have hN := hp.1
  have hn : 0 < N^θ := by positivity
  have ha := div_le_div_of_nonneg_right hz hw.le
  rw [div_div] at ha
  have hh := ha.trans (div_le_div_of_nonneg_left hp.2.1 (half_pos hn) v.dilation)
  have he : B*((‖z.1‖+‖z.2‖)/v.w) ≤ allowance N θ*(N^θ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hh hb).trans
      ((le_of_eq (show B*(C*Real.log N/(N^θ/2)) =
        2*Weight.profile_bound.choose*Weight.diff_columns.choose*(C*Real.log N)*(N^θ)⁻¹ by
         dsimp [B]; ring)).trans (mul_le_mul_of_nonneg_right hp.2.2 (by positivity)))
  exact le_trans (ℒ.variation x y z) (pow_le_pow_left₀ (by positivity) he 2)
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "t₀" => 1/(n:ℝ)
local notation "S" => UnitTorus × UnitTorus
local notation "K" => UnitTorusOperator
theorem pair_absolute (x z : α) (y : S) :
    (∑ i, |Weight.pair v.w (ℒ.beam x y.1) (ℒ.beam z y.2) i|) ≤ v.envelope := by
  let c := (1/(n:ℝ))^2/v.w^2
  have hc : 0 < c := by
    have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    have hw := v.positive
    unfold c
    positivity
  let a := ℒ.beam x y.1
  let b := ℒ.beam z y.2
  let D := Weight.profile_bound.choose
  have ha : Weight.Controlled v.w a D :=
    ℒ.beam_control x y.1
  have hb : Weight.Controlled v.w b D :=
    ℒ.beam_control z y.2
  change (∑ i, |Weight.entry c a b i|) ≤ D^2/c
  rw [le_div_iff₀ hc,Finset.sum_mul]
  have hs : (∑ i, (c*‖a i‖)*(c*‖b i‖)) ≤ D^2 := by
    refine le_of_sq_le_sq ?_ (sq_nonneg _)
    rw [sq (D^2)]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => c*‖a i‖)
      (fun i => c*‖b i‖)).trans (mul_le_mul ha.size.square hb.size.square
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  refine le_trans (Finset.sum_le_sum ?_) hs
  intro i _
  have he := Complex.abs_re_le_norm (conj (a i) * b i)
  rw [norm_mul,RCLike.norm_conj] at he
  rw [Weight.entry,abs_mul,abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc.le) hc.le).trans_eq
    (by ring)

theorem coeff_absolute (x : α) (y : S) :
    (∑ i, |ℒ.coeff x y i|) ≤ v.envelope :=
  ℒ.pair_absolute x x y

theorem shift_absolute (x : α) (y z : S) :
    (∑ i, |ℒ.shifted x y z i - ℒ.coeff x y i|) ≤ 2*v.envelope := by
  refine le_trans (Finset.sum_le_sum (fun i _ => abs_sub _ _)) ?_
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add (ℒ.pair_absolute _ _ y) (ℒ.coeff_absolute x y)

end Lens
end Critical.Tangent.FreeSum
end
