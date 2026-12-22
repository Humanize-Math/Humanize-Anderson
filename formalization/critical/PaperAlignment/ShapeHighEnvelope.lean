import PaperAlignment.ShapeHighProducts

/-! Recover the frozen equation through countably many delayed tests. The same envelope and time labels are used throughout. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighRecoverN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {h : EuclideanRealL2}

private theorem of_second {u : ℕ → ℝ} {y : ℝ}
    (hu : Tendsto (fun p => u p.2) rareIteratedLimit (𝓝 y)) :
    Tendsto u atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_,hh⟩ := (Filter.eventually_curry_iff.mp (Metric.tendsto_nhds.mp hu ε hε)).exists
  exact hh

theorem Tested.vary_frozen (he : Tested R h) (hl : Limits v ω R)
    (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms) : Frozen v ω h R := by
  intro f k
  obtain ⟨G,hG,hg,ha⟩ := vary_matrices hv hN
  let w n := (v n).window (ω n)
  let d := Direct.cleanScale (w := w) (vary_period hv hN ω)
  have he' (n) : (w n).a = matrixHeat (G n) (hG n) := ha n
  have ht : Tendsto (fun n => (w n).t/(w n).t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (div_self (w n).pos.ne').symm
  have hu := fun n => (hv n).bound (ω n) f.asLp
  have hw := hl.vary_response hv f.asLp
  have hr := ((d.kinetic hG hg he' hu hw k).add
    (d.correction hG hg he' (fun n => (w n).pos) zero_lt_one ht hu hw k)).sub
      (d.forcing k f.asLp)
  have hj := he f k
  have hh : ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ + ⟪k.asLp,Point.High.correction (R f.asLp)⟫_ℝ -
      ⟪k.asLp,f.asLp⟫_ℝ = ∫ x, h x*k.value x*R f.asLp x := by linarith only [hj]
  rw [← hh]
  apply of_second
  refine hr.congr' ?_
  have hi : ∀ᶠ n in atTop,
      (v n).frozenProduct (ω n) f.asLp k =
        (v n).product (ω n) f.asLp (((v n).window (ω n)).view.adjoint k.asLp) := by
    filter_upwards [hz,hN.eventually (eventually_ge_atTop 2),vary_lifted hv hN ω k] with n hn h₂ hk
    have hh := (hv n).unchanged h₂ hn hk
    rw [frozenProduct,product,inner_neg_right,inner_neg_right,← ((v n).a.pre (v n).index).symm,
      ← ((v n).a.pre (v n).j).symm,hh]
  filter_upwards [iterated_second.eventually hi] with p hp
  have ha := (hv p.2).test (ω p.2) f.asLp (d.test k p)
  dsimp only at ha
  have hd : d.test k p = (w p.2).view.adjoint k.asLp :=
    Direct.cleanScale_test (vary_period hv hN ω) _ _
  rw [hd] at ha
  have hc := congrArg (· - (⟪(w p.2).view.adjoint k.asLp,(w p.2).view.adjoint f.asLp⟫_ℂ).re) ha
  dsimp only at hc
  rw [add_sub_cancel_left] at hc
  rw [hp]
  simp only [hd]
  exact hc

set_option maxRecDepth 3500 in
theorem Voyage.frozen (a : Voyage v W χ L B J rates e K)
    (hl : Limits v ω R) (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms)
    (hs : ∃ θ : ℕ → ℕ, ∃ hθ : StrictMono θ, (a.sub hθ).Fields (ω ∘ θ) h) :
    Frozen v ω h R := by
  obtain ⟨θ,hθ,hh⟩ := hs
  have hr : Limits (v ∘ θ) (ω ∘ θ) R := by
    unfold Limits Weak at hl ⊢
    intro k g
    have h₀ := (hl k g).comp hθ.tendsto_atTop
    simp only [Function.comp_def] at h₀ ⊢
    exact h₀
  have hp := (a.sub hθ).products _ hr hh (hθ.tendsto_atTop.eventually hz)
  exact (hr.vary_tested (a.sub hθ).valid (a.sub hθ).large hp).vary_frozen hl a.valid a.large hz

end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighEnvelopeN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


set_option maxRecDepth 3500
open scoped ENNReal
local instance instShapeHighEnvelopeN2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instShapeHighEnvelopeN3 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (ω : ℕ → Space Ω) {h : EuclideanRealL2}

def observed (j n : ℕ) : RealOp :=
  let w := (v n).window (ω n)
  let r := a.medium ω (j,n)
  let S := (a.testing ω).S (j,n)
  w.view ∘L (w.t • ((S*r.effective*S).restrictScalars ℝ)) ∘L w.view.adjoint

theorem observed_eq (k : RareWeakPDETest) (j n : ℕ) :
    a.observed ω j n k.asLp = a.seen ω k (j,n) := rfl

theorem observed_sub {ρ : ℕ → ℕ} (ht : StrictMono ρ) (j n : ℕ) :
    (a.sub ht).observed (ω ∘ ρ) j n = a.observed ω j (ρ n) := rfl

theorem observed_bound (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ‖a.observed ω j n‖ ≤ B := by
  let D := 10*q.setup.δ
  let α : ℝ := 1/8
  let C := (Medium.ceiling α D+1)*(2*(1+α⁻¹)+1)
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have ha : 0 < α := by unfold α; norm_num
  have hD := Medium.ceiling_nonneg ha hd
  have hC : 0 ≤ C := by unfold C; positivity
  have hs := a.depth_pos j
  let B := C/(a.depth j/2)
  have hB : 0 ≤ B := div_nonneg hC (half_pos hs).le
  refine ⟨B,hB,?_⟩
  filter_upwards [(a.ratio j).eventually (lt_mem_nhds (half_lt_self hs))] with n hn
  let w := (v n).window (ω n)
  let r := a.medium ω (j,n)
  let S := (a.testing ω).S (j,n)
  obtain ⟨G,hG,hk,_⟩ := (a.valid n).record.origin.reference ((v n).prev j)
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro f
  let u := w.view.adjoint f
  have hh := r.tested_norm hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha (a.prior n j) u
  change ‖w.view (w.t • S (r.effective (S u)))‖ ≤ B*‖f‖
  refine (@chart_le w.z w.L ⟨w.lpos⟩ _).trans ?_
  unfold B
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hs),norm_smul,
    Real.norm_of_nonneg w.pos.le,mul_right_comm,mul_comm w.t]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ w.pos).mp hn.le)
    (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_left (w.lift_norm f) hC))

theorem observe :
    ∃ (ρ : ℕ → ℕ) (T : ℕ → RealOp), StrictMono ρ ∧ ∀ j f g,
      Tendsto (fun n => ⟪a.observed ω j (ρ n) f,g⟫_ℝ) atTop (𝓝 ⟪T j f,g⟫_ℝ) := by
  classical
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  choose B hb he using a.observed_bound ω
  let Y (j n : ℕ) := if ‖a.observed ω j n‖ ≤ B j then a.observed ω j n else 0
  have hy (j n) : ‖Y j n‖ ≤ B j := by
    unfold Y
    split
    · assumption
    · rw [norm_zero]
      exact hb j
  obtain ⟨ρ,T,hρ,hh⟩ := exists_weak_operator_family_subsequence_real B hb Y hy
  refine ⟨ρ,T,hρ,fun j f g => ?_⟩
  rw [real_inner_comm g (T j f)]
  refine ((hh j).2 g f).congr' ?_
  filter_upwards [hρ.tendsto_atTop.eventually (he j)] with n hn
  unfold Y
  rw [if_pos hn,real_inner_comm]



def Envelope (h : EuclideanRealL2) : Prop :=
  ∀ k : RareWeakPDETest, ∃ (A : ℝ) (p : ℕ), 0 ≤ A ∧ ∀ (i : ℕ) (g : Coordinates 4 → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) (N : ℝ), 0 ≤ N →
    (∀ y, rareProfileWeight y * ‖g y‖ ≤ N) →
    ∀ ε > 0, ∀ᶠ n in atTop,
    ‖⟪a.observed ω i n k.asLp,rareContinuousCompactLp g hg hc⟫_ℝ -
        (∫ y, h y * rareScaledHeatFn (1/8*a.depth i) k.value y *
           rareEuclideanHeatAtTime (1/8*a.depth i) (rareContinuousCompactLp g hg hc) y)‖ ≤
        A*((i:ℝ)+1)^p * a.depth i*N+ε

private theorem envelope_le {F : ℕ → ℝ} {a b : ℝ}
    (ht : Tendsto F atTop (𝓝 a)) (hb : ∀ ε > 0, ∀ᶠ n in atTop, F n ≤ b+ε) : a ≤ b := by
  by_contra! h
  have hh := le_of_tendsto ht (hb _ (half_pos (sub_pos.mpr h)))
  linarith

theorem identify (hf : a.Envelope ω h) :
    ∃ (ρ : ℕ → ℕ) (hρ : StrictMono ρ), (a.sub hρ).Fields (ω ∘ ρ) h := by
  obtain ⟨ρ,T,hρ,hT⟩ := a.observe ω
  refine ⟨ρ,hρ,fun k => ⟨fun j => T j k.asLp,?_,?_⟩⟩
  · intro j g
    simp only [← observed_eq,observed_sub]
    exact hT j k.asLp g
  obtain ⟨A,p,hA,hk⟩ := hf k
  refine ⟨A,p,hA,?_⟩
  intro j g hg hc N hN hgate
  rw [radii_square]
  apply envelope_le ((hT j k.asLp (rareContinuousCompactLp g hg hc)).sub_const _).norm
  exact fun ε hε => hρ.tendsto_atTop.eventually (hk j g hg hc N hN hgate ε hε)

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighWeightedN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (ω : ℕ → Space Ω) {h : EuclideanRealL2}

theorem lower (j : ℕ) : 1/2*Alarm.shrink q^j ≤ a.radii j := by
  apply Real.le_sqrt_of_sq_le
  rw [depth,mul_pow,← pow_mul,Nat.mul_comm j,pow_mul,shrink_sq,inv_pow,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((by norm_num : ((1:ℝ)/2)^2 ≤ 1/4).trans a.pos.1)
    (inv_nonneg.mpr (pow_nonneg (add_pos zero_lt_one q.setup.ratio).le _))

theorem upper (j : ℕ) : a.radii j ≤ 1 :=
  (a.radii_small j).trans (mul_le_of_le_one_right zero_le_one
    (pow_le_one₀ (shrink_pos q).le (shrink_lt q).le))

theorem heat_pos (j : ℕ) : 0 < 1/8*a.depth j := mul_pos (by norm_num) (a.depth_pos _)

theorem weighted {d : RareWeightedProbeFamily} {G : RareWeightedTestIndex → ℕ → ℝ}
    (hw : Weighted d (a.observed ω) G (fun j n => (v n).relative j))
    (hm : Matches d G a.heat_pos h) :
    ∃ (ρ : ℕ → ℕ) (hρ : StrictMono ρ), (a.sub hρ).Fields (ω ∘ ρ) h := by
  obtain ⟨ρ,T,hρ,hT⟩ := a.observe ω
  have hh := weighted_weak_error ((hw.sub hρ).weak hT)
    a.heat_pos (fun j R Q i k => (hm j R Q i k).comp hρ.tendsto_atTop)
    a.radii_pos a.upper (by norm_num : (0:ℝ) < 1/2) (shrink_pos q) a.lower
    (fun j => (a.ratio j).sqrt.comp hρ.tendsto_atTop)
  refine ⟨ρ,hρ,fun k => ⟨fun j => T j k.asLp,?_,?_⟩⟩
  · intro j g
    simp only [← observed_eq,observed_sub]
    exact hT j k.asLp g
  obtain ⟨A,p,hA,hk⟩ := hh k
  refine ⟨A,p,hA,?_⟩
  intro j g hg hc N hN hgate
  have hb := hk j g hg hc N hN hgate
  dsimp only at hb
  rw [radii_square] at hb ⊢
  exact hb

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighScheduleN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Classical


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (d : RareWeightedProbeFamily)

include a in
theorem spent_zero : Tendsto (fun n => (v n).spent) atTop (𝓝 0) := by
  have hh := (((tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp a.large).pow 2).div_const 16
  rw [zero_pow (by decide : 2 ≠ 0),zero_div] at hh
  exact squeeze_zero (fun n => (v n).spent_small.1) (fun n => (v n).spent_small.2) hh

theorem balance_limit (j : ℕ) :
    Tendsto (fun n => (v n).balance j) atTop (𝓝 (1/8*a.depth j)) := by
  simpa only [sub_zero] using ((a.ratio j).const_mul (1/8)).sub a.spent_zero

include a in
theorem width_ok (j : ℕ) : ∀ᶠ n in atTop, (v n).width j = (v n).balance j :=
  ((a.balance_limit j).eventually (lt_mem_nhds (a.heat_pos j))).mono fun _ hn => if_pos hn

def endpoint (j R i : ℕ) : Endpoint where
  f := d.test R i
  compact := d.compact R i
  B := (d.lipschitz R i).choose
  regular := (d.lipschitz R i).choose_spec
  t := fun n => (v n).width j
  positive n := by unfold width; split <;> first | assumption | exact zero_lt_one
  final := 1/8*a.depth j
  pos := a.heat_pos j
  tendsto := (a.balance_limit j).congr' ((a.width_ok j).mono fun _ he => he.symm)

def left (n : ℕ) := let u := fromIndex n; a.endpoint d u.1 u.2.1 u.2.2.2.1

def right (n : ℕ) := let u := fromIndex n; a.endpoint d u.1 u.2.2.1 u.2.2.2.2

def statistic := vary_family W χ v (a.left d) (a.right d)

theorem coordinate (j R Q i k : ℕ) :
    Endpoint.target (a.left d (Alarm.index (j,R,Q,i,k))) (a.right d (Alarm.index (j,R,Q,i,k))) =
      rareLinearDiagonal (a.heat_pos j) (1/8*a.depth j) (d.asLp R i) (d.asLp Q k) := by
  unfold left right
  rw [fromIndex_index]
  rfl

theorem matching {ρ : ℕ → ℕ} (ht : StrictMono ρ) (ω : ℕ → Space Ω) (h : EuclideanRealL2)
    (he : ∀ i, Tendsto (fun n => a.statistic d (ρ n) (ω n) i) atTop
      (𝓝 ⟪Endpoint.target (a.left d i) (a.right d i),h⟫_ℝ)) :
    Matches d (fun u n => a.statistic d (ρ n) (ω n) (Alarm.index u))
      (a.sub ht).heat_pos h := by
  intro j R Q i k
  have hh := he (Alarm.index (j,R,Q,i,k))
  rw [a.coordinate] at hh
  exact hh

end Voyage
end PointCut.Look
end Critical.Shield.Method
end
