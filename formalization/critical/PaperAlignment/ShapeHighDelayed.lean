import PaperAlignment.ShapeHighEnvelope

/-! Subtract the cut field, preserving the original profile in the microscopic Gaussian term. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighDelayedN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
    (d : RareWeightedProbeFamily)

set_option maxRecDepth 3500 in
theorem delayed_eq (ω : ℕ → Space Ω) (j n : ℕ) (f g : EuclideanRealL2) :
    ⟪a.observed ω j n f,g⟫_ℝ = (v n).delayed j (ω n) f g := by
  let w := (v n).window (ω n)
  let r := a.medium ω (j,n)
  let S := (a.testing ω).S (j,n)
  change ⟪w.view (w.t • S (r.effective (S (w.view.adjoint f)))),g⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_right,real_inner_smul_left,real_pair,
    show S = terminalSmoothing (1/8) ((v n).pastTime j) (by norm_num)
      ((v n).a.r.pos _) from rfl,terminalSmoothing_inner_symmetric,r.symm_eff]
  have he : r.effective = (v n).atDelay j (ω n) := a.screened ω (j,n)
  rw [he]
  rfl

def delta (u : RareWeightedTestIndex) (n : ℕ) (z : Space Ω) :=
  (v n).delayed u.1 z (d.asLp u.2.1 u.2.2.2.1) (d.asLp u.2.2.1 u.2.2.2.2) -
    a.statistic d n z (Alarm.index u)

def Changes (price : ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ R Q i k,
    let u : RareWeightedTestIndex := (j,R,Q,i,k)
    Paid P v price (a.delta d u) (fun n => bill d u C p ((v n).relative j))

theorem identifies {price : ℝ} (hc : a.Changes d price) :
    vary_Identifies W χ v price (budget rates) := by
  classical
  obtain ⟨C,p,hC,hh⟩ := hc
  obtain ⟨J₀,hJ⟩ := eventually_atTop.mp hh
  let I := {u : RareWeightedTestIndex // J₀ ≤ u.1}
  let cost (i : I) (n : ℕ) := bill d i.val C p ((v n).relative i.val.1)
  have he (i : I) : Paid P v price (a.delta d i.val) (cost i) :=
    hJ _ i.property _ _ _ _
  choose err herr hh using he
  let bad (i : I) (n : ℕ) := {ω | cost i n + err i n < ‖a.delta d i.val n ω‖}
  let test (j : ℕ) := (Encodable.decode (α := I) j).elim
    (fun _ : ℕ => (∅ : Set (Space Ω))) bad
  refine ⟨a.left d,a.right d,test,?_,?_⟩
  · intro j
    unfold test
    cases Encodable.decode (α := I) j with
    | none => exact ⟨price+1,by linarith,.of_forall fun _ => by simp⟩
    | some i => exact hh i
  intro θ ω h hθ _ _ hp hb hz R hR
  apply (a.sub hθ).frozen hR hz
  refine (a.sub hθ).weighted ω ?_ (a.matching d hθ ω h hp)
  refine ⟨C,p,hC,?_⟩
  filter_upwards [eventually_ge_atTop J₀] with j hj
  intro R Q i k
  let u : I := ⟨(j,R,Q,i,k),hj⟩
  refine ⟨err u ∘ θ,(herr u).comp hθ.tendsto_atTop,?_⟩
  filter_upwards [hb (Encodable.encode u)] with n hn
  change ω n ∉ test (Encodable.encode u) (θ n) at hn
  unfold test at hn
  rw [Encodable.encodek] at hn
  rw [delayed_eq]
  exact le_of_not_gt hn

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighCostsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
    (d : RareWeightedProbeFamily)

def Ordinary : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ᶠ j in atTop, ∀ R Q i k,
    Forecast.Applied P v (a.delta d (j,R,Q,i,k))
      (fun n => (v n).relative j) C (units d R Q i k) p

theorem changes {price : ℝ} (hb : a.Ordinary d) (hr : price < 3) :
    a.Changes d price := by
  obtain ⟨C,p,hC,hh⟩ := hb
  refine ⟨Increment.cost C,4,Increment.cost_nn hC,hh.mono fun j hj R Q i k => ?_⟩
  have hu : 0 ≤ units d R Q i k :=
    mul_nonneg (rareWeightedProbeNorm_nonneg _ (d.compact R i))
      (rareWeightedProbeNorm_nonneg _ (d.compact Q k))
  have he := (hj R Q i k).paid hC hu a.large hr
  simpa only [mul_comm (units d R Q i k),bill,Increment.count] using he

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighAnchoredN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open scoped ComplexConjugate


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (d : RareWeightedProbeFamily)

theorem inputs (j R i : ℕ) :
    ∀ᶠ n in atTop, ∀ ω : Space Ω, (v n).input j ω (d.asLp R i) =
      (v n).translated n (a.endpoint d j R i) := by
  have hp := vary_large_period a.valid a.large
  filter_upwards [eventually_compactSupport_subset_rareCenteredOpenCell hp (d.compact R i),
    a.width_ok j] with n hn hw
  intro ω
  apply physical_input (v n) j ω (a.endpoint d j R i) n hn
  have ht := Mass.pos (v n).x
  change _ = _ + _ * (v n).width j
  rw [hw,balance,credit_spent]
  field_simp
  ring

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighFromCutN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open scoped ComplexConjugate


theorem vary_family_eq (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (v : ℕ → Look Ω m) (f g : ℕ → Endpoint) (n i : ℕ)
    (z : Space Ω) :
    vary_family W χ v f g n z i = (v n).fromCut W (χ n) ((v n).translated n (f i))
      ((v n).translated n (g i)) z := by
  by_cases h : (v n).Late
  · rw [vary_family,if_pos h,heatFamily,translated_late _ _ _ h,translated_late _ _ _ h,
      fromCut,if_pos h,centered]
    congr 2
    funext y
    rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
      ← Complex.ofReal_mul,Complex.re_ofReal_mul,← sq]
    rfl
  · rw [vary_family,if_neg h,fromCut,if_neg h,rawOperator,raw_pair _ _ _ _ h]
    rfl

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (d : RareWeightedProbeFamily)

theorem difference (j R Q i k : ℕ) :
    ∀ᶠ n in atTop, ∀ z : Space Ω,
    let b := v n
    let F := b.input j z (d.asLp R i)
    let G := b.input j z (d.asLp Q k)
    a.delta d (j,R,Q,i,k) n z = radiusTime b.x * Flux.pair F G (b.atDelay j z) -
      b.fromCut W (χ n) F G z := by
  filter_upwards [a.inputs d j R i,a.inputs d j Q k] with n hn hm
  intro z b F G
  have he : a.left d (Alarm.index (j,R,Q,i,k)) = a.endpoint d j R i := by
    rw [left,fromIndex_index]
  have hg : a.right d (Alarm.index (j,R,Q,i,k)) = a.endpoint d j Q k := by
    rw [right,fromIndex_index]
  rw [delta,statistic,vary_family_eq,he,hg,← hn z,← hm z]
  rfl

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighSeparationN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

include a

theorem coupling_zero :
    Tendsto (fun n => coupling (v n).a.i.strength (v n).a.i.ε) atTop (𝓝 0) := by
  have ht := a.large.inv_tendsto_atTop.sqrt.const_mul (2*Real.pi)
  rw [Real.sqrt_zero,mul_zero] at ht
  refine squeeze_zero (fun n => div_nonneg (v n).a.i.coupling_pos.le (Real.sqrt_nonneg _))
    (fun n => ?_) ht
  change (v n).a.i.strength/Real.sqrt (v n).N ≤ 2*Real.pi*Real.sqrt (v n).N⁻¹
  rw [Real.sqrt_inv,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (a.valid n).record.strength (Real.sqrt_nonneg _)

theorem bias_zero (hm : MovingProbes m) (j : ℕ) (f g : EuclideanRealL2) :
    Tendsto (fun n => (v n).bias P j f g) atTop (𝓝 0) := by
  have hp := a.coupling_zero.rpow_const (p := 63/32) (Or.inr (by norm_num))
  have hh := (hp.const_mul (‖f‖*‖g‖)).div (a.ratio j) (a.depth_pos j).ne'
  rw [Real.zero_rpow (by norm_num : (63:ℝ)/32 ≠ 0),mul_zero,zero_div] at hh
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero (fun _ => abs_nonneg _)
    (fun n => ?_) hh)
  have ht : 0 < (v n).pastTime j := (v n).a.r.pos _
  exact (le_div_iff₀' (div_pos ht (Mass.pos _))).mpr
    ((a.valid n).bias_bound hm j (a.earlier n j) f g)

theorem fine_small :
    Tendsto (fun n => radiusTime (v n).fine/radiusTime (v n).x) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp a.large).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
  refine ht.congr fun n => ?_
  rw [radiusTime,fine,fineTime_eq,mul_pow]
  exact (mul_div_cancel_right₀ _ (Mass.pos _).ne').symm

theorem earlier_index (j : ℕ) :
    ∀ᶠ n in atTop, (v n).index ≤ (v n).prev j := by
  filter_upwards [a.fine_small.eventually (gt_mem_nhds (half_pos (a.depth_pos j))),
    (a.ratio j).eventually (lt_mem_nhds (half_lt_self (a.depth_pos j))),
    a.large.eventually_ge_atTop 2] with n hn hh hN
  let b := v n
  have hf : radiusTime b.fine < b.pastTime j :=
    (div_lt_div_iff_of_pos_right (Mass.pos _)).mp (lt_trans hn hh)
  obtain ⟨s,hs⟩ := (a.valid n).cut hN
  rw [← hs]
  cases s with
  | initial _ => exact Nat.zero_le _
  | mesh k _ hl _ =>
    change k ≤ b.prev j
    by_contra! h
    have hh : b.date j ≤ b.fine := (b.a.r.logPoint_mono h).trans hl
    have ht : radiusTime (b.date j) ≤ radiusTime b.fine := by
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hh) _
    rw [date_time _ _ (a.earlier_mesh n j)] at ht
    exact (not_lt.mpr ht) hf

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighIncrementsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem breakdown (j R Q i k : ℕ) :
    ∀ᶠ n in atTop, ∀ z : Space Ω,
    let b := v n
    let f := d.asLp R i
    let g := d.asLp Q k
    a.delta d (j,R,Q,i,k) n z = b.bias P j f g + b.initialPart W (χ n) j f g z +
      ((∑ t ∈ Finset.Ico b.index (b.prev j+1), b.driftPart P j f g t z) +
        (∑ t ∈ Finset.Ico b.index (b.prev j), b.jumpPart P j f g t z)) := by
  filter_upwards [a.difference d j R Q i k,a.earlier_index j] with n hn hi
  intro z b f g
  have he : b.reading P j f g (b.prev j) (b.date j) z = radiusTime b.x *
      Flux.pair (b.smooth j f) (b.smooth j g) (b.atDelay j z) - b.bias P j f g := by
    simp only [reading,centeredKernelStatistic,bias,delayed,input_eq,
      b.delayed_field j (a.earlier_mesh n j),Flux.pair_apply]
  have hw := hn z
  dsimp only at hw
  rw [input_eq,input_eq] at hw
  rw [hw,← telescope _ _ _ _ _ _ hi,he,initialPart]
  ring

end Voyage
end PointCut.Look
end Critical.Shield.Method
end
