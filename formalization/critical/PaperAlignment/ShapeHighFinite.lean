import PaperAlignment.ShapeHighTight

/-! Initial Gaussian limit for bounded insertion indices. Each
Laplace transform is computed with its own mollifier. The uniform
coefficient is inherited from the unit mass of the profile. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighBareN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Direct
open scoped ComplexConjugate

variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {d : ℕ} {h : EuclideanRealL2}


def vary_compactFamily (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (v : ℕ → Look Ω m) (a : Direct.List)
    (n : ℕ) (z : Space Ω) (i : ℕ) :=
  Alarm.raw (χ n) (Seed.copy W 0) (v n).a.i (((v n).window z).testC (a.pair i)) z


theorem vary_initial_entries (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) (a : Direct.List)
    (hu : ∀ᶠ n in atTop, ω n ∉ changed (χ n) (Seed.copy W 0) B (v n).a.i)
    (ht : ∀ i, Tendsto (fun n => vary_compactFamily W χ v a n (ω n) i) atTop
      (𝓝 ⟪a.test i,h⟫_ℝ)) (i j : ℕ) :
    let k := a.probe i
    let l := a.probe j
    Tendsto (fun n => (v n).initial (ω n) k.asLp l.asLp) atTop (𝓝 (Direct.charge h k l.asLp)) := by
  intro k l
  choose c hc hmass using fun n => (hv n).record.born
  have hp := vary_period hv hN ω
  have hh := (ht (Nat.pair i j)).sub ((vary_negligible_mass hv hN hj hmass).mul_const ⟪k.asLp,l.asLp⟫_ℝ)
  rw [zero_mul,sub_zero] at hh
  have he : a.pair (Nat.pair i j) = Direct.prod k l := by
    simp only [Direct.List.pair,Nat.unpair_pair]
    rfl
  rw [charge_prod,← he]
  refine hh.congr' ?_
  filter_upwards [hu,eventually_support_subset_rareCenteredOpenCell hp k,
    eventually_support_subset_rareCenteredOpenCell hp l] with n hn hk hl
  dsimp only [vary_compactFamily]
  rw [he,initial_pair _ (hc n) hn k l hk hl]

end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighDenseN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Direct
open scoped ComplexConjugate

variable {ω : ℕ → Space Ω} {z : Space Ω} {R : Point.High.Inverse} {d : ℕ}
    {h : EuclideanRealL2}

theorem vary_initial_limit (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) (a : Direct.List)
    (hu : ∀ᶠ n in atTop, ω n ∉ changed (χ n) (Seed.copy W 0) B (v n).a.i)
    (ht : ∀ i, Tendsto (fun n => vary_compactFamily W χ v a n (ω n) i) atTop
      (𝓝 ⟪a.test i,h⟫_ℝ)) (k : RareWeakPDETest) (y : EuclideanRealL2) :
    Tendsto (fun n => (v n).initial (ω n) k.asLp y) atTop (𝓝 (Direct.charge h k y)) := by
  have hc : ∀ᶠ n in atTop, radiusTime (v n).x * ‖((v n).a.pre 0).V (ω n)‖ ≤ Direct.price q d :=
    .of_forall fun n =>
    (hv n).price (hj n) (ω n) 0 (Nat.zero_le _)
  refine initial_extend a hc k h (fun i => ?_) y
  let l := a.probe i
  have he := initial_extend a hc l h (fun j => vary_initial_entries hv hN hj a hu ht i j) k.asLp
  have hs : Direct.prod k l = Direct.prod l k := by
    unfold Direct.prod
    congr 1
    exact mul_comm _ _
  rw [charge_prod,hs,← charge_prod]
  exact he.congr' (.of_forall fun _ => initial_swap _ _)

end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighFiniteN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {d : ℕ} {h : EuclideanRealL2}

theorem vary_early (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) :
    ∀ᶠ n in atTop, (v n).index = 0 := by
  let G := (1+q.setup.g)^(d+1)
  have hc := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 20)).comp hN).pow 2).mul_const G
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at hc
  filter_upwards [hN.eventually (eventually_ge_atTop (2:ℝ)),hc.eventually
    (gt_mem_nhds zero_lt_one)] with n hn hc
  let b := v n
  have he : b.fine < b.a.r.logPoint 0 := by
    have hh := (hv n).few (hj n)
    rw [← (hv n).record.origin.at_start] at hh
    rw [← Real.exp_lt_exp,Mesh.logPoint,min_eq_left (Nat.zero_le _),
      Real.exp_log (Real.sqrt_pos.mpr (b.a.r.pos _)),fine,fineTime_eq]
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt (b.a.r.pos _).le]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_lt
      ((mul_assoc _ _ _).symm.trans_lt (mul_lt_of_lt_one_left (b.a.r.pos 0) hc))
  obtain ⟨c,hc⟩ := (hv n).cut hn
  rw [← hc]
  cases c with
  | initial _ => rfl
  | mesh i _ hi _ => exact (not_le.mpr he ((b.a.r.logPoint_mono (Nat.zero_le i)).trans hi)).elim

private theorem pair_loss (w : Window) (V : UnitTorusOperator) {K : ℝ} (hb : w.t*‖V‖ ≤ K)
    (k y : EuclideanRealL2) (u : UnitTorusL2) :
    |w.t*(⟪w.view.adjoint k,-V (w.view.adjoint y)⟫_ℂ).re -
      w.t*(⟪w.view.adjoint k,-V u⟫_ℂ).re| ≤ K*‖k‖*‖u-w.view.adjoint y‖ := by
  rw [← mul_sub,← Complex.sub_re,← inner_sub_right,neg_sub_neg,← map_sub,abs_mul,abs_of_pos w.pos]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)) w.pos.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (w.lift_norm k) (V.le_opNorm _) (norm_nonneg _) (norm_nonneg _)) w.pos.le).trans ?_
  rw [mul_left_comm ‖k‖,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)

theorem Limits.vary_initial_frozen (hl : Limits v ω R)
    (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) (a : Direct.List)
    (hu : ∀ᶠ n in atTop, ω n ∉ changed (χ n) (Seed.copy W 0) B (v n).a.i)
    (ht : ∀ i, Tendsto (fun n => vary_compactFamily W χ v a n (ω n) i) atTop
      (𝓝 ⟪a.test i,h⟫_ℝ)) :
    Frozen v ω h R := by
  intro f k
  have hs := (hl.vary_strong hv hN hj f.asLp).norm.const_mul (Direct.price q d * ‖k.asLp‖)
  rw [norm_zero,mul_zero] at hs
  refine (vary_initial_limit hv hN hj a hu ht k (R f.asLp)).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hs)
  filter_upwards [vary_early hv hN hj] with n hn
  rw [Real.dist_eq,frozenProduct,hn,← Valid.response_eq (hv n),← Valid.solution_eq (hv n)]
  exact pair_loss ((v n).window (ω n)) _ ((hv n).price (hj n) _ _ (Nat.zero_le _))
    k.asLp (R f.asLp) ((v n).solution (ω n) f.asLp)

end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighFiniteLawN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

variable {d : ℕ}

theorem vary_compact_laplace (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (a : Direct.List) :
    Laplace (supply P) (fun n => (v n).N) (budget rates)
      a.test (vary_compactFamily W χ v a) := by
  obtain ⟨z,_⟩ := (show ∀ᵐ _ ∂(supply P), True from .of_forall fun _ => trivial).exists
  let w n := (v n).window z
  let ψ := a.ψ w
  let i n := (v n).a.i
  constructor
  · intro s r n θ
    exact (raw_combination (χ n) (Seed.copy W 0) (i n) (fun j : s => (r j : ℝ))
      (fun j => ψ n j) θ).1
  intro s r θ η hη
  have hp := vary_period hv hN (fun _ => z)
  filter_upwards [a.size hp s r] with n hn
  let F := ∑ j : s, (r j : ℝ) • ψ n j
  let X (z : Space Ω) := ∑ j : s, (r j : ℝ)*Alarm.raw (χ n) (Seed.copy W 0) (i n) (ψ n j) z
  obtain ⟨ht,ht'⟩ := raw_combination (χ n) (Seed.copy W 0) (i n) (fun j : s => (r j : ℝ))
    (fun j => ψ n j) θ
  have hz : 0 < mgf X (supply P) (θ*(i n).length) := mgf_pos ht
  have hF := ((χ n).norm_integral_smul_test_le (i n).positive F).trans hn
  have hS : (i n).strength^2 ≤ budget rates :=
    (pow_le_pow_left₀ (i n).coupling_pos.le (hv n).record.strength 2).trans (le_max_left _ _)
  apply (Real.log_le_iff_le_exp hz).mp
  apply (div_le_iff₀ (i n).length_pos).mp
  have hh := ht'.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) hF 2) (sq_nonneg _)
      (mul_nonneg (by positivity) (budget_nonneg rates)))
  exact hh.trans (by linarith only [hη])


theorem vary_finite_law (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) {p : ℝ} (hp : p < 3) :
    ∃ s : Point.High.Tests (supply P) (fun n => (v n).N) (budget rates) p,
      ∀ θ ω h, Point.High.Selected s θ ω h →
        ∀ R, Limits (v ∘ θ) ω R → Frozen (v ∘ θ) ω h R := by
  obtain ⟨a⟩ := Direct.exists_list
  let F (_ n : ℕ) := changed (χ n) (Seed.copy W 0) B (v n).a.i
  let s := (vary_compact_laplace hv hN a).tests p F
    (fun _ => ⟨3,hp,.of_forall fun n => clipped (hv n)⟩)
  refine ⟨s,?_⟩
  intro θ ω h hθ R hl
  exact hl.vary_initial_frozen (χ := χ ∘ θ) (fun n => hv (θ n)) (hN.comp hθ.mono.tendsto_atTop)
    (fun n => hj (θ n)) a (hθ.avoid 0) hθ.limit

end PointCut.Look
end Critical.Shield.Method
end
