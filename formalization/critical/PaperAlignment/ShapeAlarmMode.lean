import PaperAlignment.ShapeAlarmCharges

/-! Prefix costs control the common zero mode and all fixed mean profile tests. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxBriefN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}



theorem vary_reduce_cost {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {z₁ a f : ℝ} (h : m.Profiles)
    (hχ : OnSegment χ φ ψ) (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f)
    (hp : PointEstimates v f z₁ a) (b : ∀ n, Scan.Base (v n))
    (hs : Tendsto (fun n => previousCost (v n) (b n).p) atTop (𝓝 0)) :
    Tendsto (fun n => driftCost (v n)) atTop (𝓝 0) := by
  obtain ⟨K,C,N,hK,hC,hc⟩ := Mark.segment_slow (L := L) (B := B) W φ ψ m h hz₁ hu ha hf
  have hh := hs.add ((short_limit q C).comp hlen)
  rw [add_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg
    (fun j hj => cost_nonneg (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) ?_ hh
  filter_upwards [hlen.eventually_ge_atTop N,hp _ hK] with n hn hm
  obtain ⟨tₛ,htₛ,heq⟩ := hχ n
  have hor' := hor n
  rw [heq] at hor'
  exact total_bound (hor n) (b n) hC (fun j hj x hx =>
    hc htₛ hor' hn (full (v n)) j hj x hx (hm j hj x hx))

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMeanJumpsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

theorem vary_jump_limit {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    (ho : ∀ n, (v n).p.Origin W (χ n) L B) (hmv : MovingProbes m)
    (hlen : Tendsto (length v) atTop atTop) :
    Tendsto (fun n => jumpCost (full (v n))) atTop (𝓝 0) := by
  obtain ⟨A,N,d,hA,hd,h⟩ := jump_exponential q
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) d hd).comp hlen).const_mul
    (q.setup.loss.K*A)
  rw [mul_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_ hh
  filter_upwards [hlen.eventually_ge_atTop N] with n hn
  let r := full (v n)
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*length v n :=
    (Nat.cast_le.mpr (r.prior.trans (v n).inside.le)).trans
      ((v n).p.r.count.trans (mul_le_mul_of_nonneg_left (ho n).start.low q.setup.loss.pos.le))
  refine (Finset.sum_le_sum (s := Finset.range r.k)
    (fun j hj => h r (ho n) hmv hn (Finset.mem_range.mp hj))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk (mul_nonneg hA (Real.exp_pos _).le)).trans_eq ?_
  dsimp only [Function.comp_apply,length]
  rw [Real.rpow_one,neg_mul]
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMeanStartN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

open scoped ComplexConjugate
local instance instShapeAlarmAlarmFluxMeanStartN2 : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance instShapeAlarmAlarmFluxMeanStartN3 : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

open Trajectory.FirstContact.Contact Scan Collar
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}



variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {A : ℝ}

theorem vary_initialJ_limit (hχ : OnSegment χ φ ψ) (h : m.Profiles) (hmv : MovingProbes m)
    (hlen : Tendsto (length v) atTop atTop) (hA : 0 ≤ A) (hb : 0 < B)
    (hs : Boot.VarySize W χ L B A v) :
    Tendsto (fun n => initialJ (v n)) atTop (𝓝 1) := by
  obtain ⟨_,_,N₁,_,_,htape⟩ := Mark.segment_defect_tape (L := L) (B := B) W φ ψ m h
  obtain ⟨D,N₂,hD,hM⟩ := Mark.segment_defect_moments (L := L) W φ ψ m hA hb
  obtain ⟨C,_,hc⟩ := mode_error
  have hh := (billJ_small.comp hlen).const_mul (C*D)
  rw [mul_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hlen.eventually_ge_atTop N₁,hlen.eventually_ge_atTop N₂,
    hlen.eventually_ge_atTop 1,hs] with n hn₁ hn₂ hn₃ hn
  obtain ⟨c,ho,hs,hm⟩ := hn
  obtain ⟨tₛ,htₛ,heq⟩ := hχ n
  rw [heq] at ho
  obtain ⟨F,hF,_,he⟩ := htape htₛ ho.origin hn₁
  have hvar := hM htₛ ho hn₂ hs hm F hF he
  let x := Boot.start (v n)
  let V := fun z => J (full (v n)) 0 x z - 1
  have he' : (fun z => ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (V z)) =
      F ∘ m.data W (segment φ ψ tₛ htₛ) (v n).p.i (v n).p.r 0 := he
  have hh₀ : Moments (supply P) id (fun z => ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (V z))
      (Real.exp x) (length v n) D (1/Real.sqrt (length v n)) := by
    rw [he']
    exact hvar
  rw [Real.norm_eq_abs,initialJ_shift ho.origin]
  exact hc (Real.exp_pos _) hn₃ hD (by positivity : 0 ≤ 1/Real.sqrt (length v n))
    (Force.eighth x) V
    (subtract_one (controlJ _ ho.origin hmv (Nat.zero_le _) (Boot.start_region (v n))).1) hh₀

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxClockN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem vary_endpoint_bound {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {A K : ℝ} (hχ : OnSegment χ φ ψ)
    (ho : ∀ n, (v n).p.Origin W (χ n) L B) (h : m.Profiles) (hmv : MovingProbes m)
    (hlen : Tendsto (length v) atTop atTop) (hA : 0 ≤ A) (hb : 0 < B)
    (hs : Boot.VarySize W χ L B A v)
    (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hd : Tendsto (fun n => driftCost (v n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, zeroMode (v n) 0 ≤ K := by
  have hh := (vary_initialJ_limit hχ h hmv hlen hA hb hs).add (hd.add (vary_jump_limit ho hmv hlen))
  rw [add_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hK)] with n hn
  have hp : 0 < (β/6)^(1/4:ℝ) := Real.rpow_pos_of_pos (div_pos q.beta (by norm_num)) _
  apply le_of_mul_le_mul_left _ hp
  refine (mul_le_mul_of_nonneg_right (multiplier_min (ho n)) (nonnegative (ho n) 0)).trans
    (le_trans ?_ (le_of_lt hn))
  linarith only [(abs_le.mp (end_control (ho n))).2]

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxShapeN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

open scoped ComplexConjugate
local instance instShapeAlarmAlarmFluxShapeN2 : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance instShapeAlarmAlarmFluxShapeN3 : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

open Trajectory.FirstContact.Contact Scan Collar
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}



theorem segment_shape (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) :
    ∃ C N : ℝ, 0 ≤ C ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {a : Visit (law P : Measure (Space Ω)) s}, a.p.Origin W (segment φ ψ tₛ htₛ) L B → N ≤ a.p.i.length →
      ∀ (r : Scan.Track a) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {t : ℝ} (ht : 0 < t), t = 1/4 * radiusTime x → ∀ (f : UnitTorusDomain) (F : ContinuousMap UnitTorus ℝ),
      (∀ᵐ y ∂ν, (f:UnitTorusL2) y = (F y:ℂ)) →
      let S := torusFourierHeat (L := 1) t ht.le
      |(∫ z, (⟪S f,J r j x z (S f)⟫_ℂ).re ∂supply P) - meanJ r j x * ‖(f:UnitTorusL2)‖^2| ≤
        C * radiusTime x * (2 * ‖(f:UnitTorusL2)‖ * ‖bareDomainOperator 1 f‖) := by
  obtain ⟨H,b,N,hH,hb,h₀⟩ := Mark.segment_tape_sources (L := L) (B := B) W φ ψ m h
    (by norm_num : (0:ℝ) < 1/4) (1/4)
  obtain ⟨C,hC,hc⟩ := second_moment hb hH
  refine ⟨C,N,hC,?_⟩
  intro tₛ htₛ s a ho hn r j hj x hx t ht ht' f F hf S
  have ht₁ : 4*t ≤ 1 := by
    rw [ht',show 4*(1/4*radiusTime x) = radiusTime x by ring]
    exact (r.interval hx).2.trans (a.p.r.unit _ ((hj.trans r.prior).trans_lt a.inside))
  obtain ⟨T,_,hT,hv⟩ := h₀ htₛ ho hn r j hj x hx ht ht'.ge ht'.le ht₁
  obtain ⟨hd,hs⟩ := controlJ r ho hmv hj hx
  obtain ⟨U,hu⟩ := hd.avg_exists (supply P)
  have he (y : UnitTorus) : |(physicalHeatSmoothedKernel ht U (0,y)).re| ≤
      H*(Real.exp x)⁻¹^4*edge b (Real.exp x) 0 y := by
    unfold physicalHeatSmoothedKernel
    rw [averaged (supply P) hd hu,← Real.norm_eq_abs]
    let w := Real.exp x
    have hw : 0 < w := Real.exp_pos x
    refine (norm_integral_le_of_norm_le
      (integrable_const (H*w⁻¹^4*edge b w 0 y)) (.of_forall fun z => ?_)).trans_eq ?_
    · have h₁ := hT.edges (m.data W (segment φ ψ tₛ htₛ) a.p.i a.p.r j z) 0 y
      change |(T ∘ m.data W (segment φ ψ tₛ htₛ) a.p.i a.p.r j) z (0,y)| ≤ _ at h₁
      rw [← hv] at h₁
      change |(radiusTime x)⁻¹ * raw ht (J r j x z) (0,y)| ≤ _ at h₁
      rw [abs_mul,abs_of_pos (inv_pos.mpr (pos x))] at h₁
      rw [Real.norm_eq_abs]
      change |raw ht (J r j x z) (0,y)| ≤ _
      refine (show |raw ht (J r j x z) (0,y)| ≤
        w^2 * (H*w⁻¹^6*edge b w 0 y) from (inv_mul_le_iff₀ (pos x)).mp h₁).trans_eq ?_
      field_simp
      ring
    · rw [integral_const,measureReal_univ_eq_one,one_smul]
  unfold meanJ
  rw [← averaged (supply P) hd hu,← averaged (supply P) hd hu]
  exact (mean_error ht U (flat_of_average (supply P) ht hu hs) f F hf).trans
    (mul_le_mul_of_nonneg_right (hc (Real.exp_pos _) _
      (Complex.continuous_re.comp ((continuous_physicalHeatSmoothedKernel ht U).comp
        (continuous_const.prodMk continuous_id))) he) (by positivity))

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxProfileN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {c : ℝ}

theorem vary_profile (h : m.Profiles) (hmv : MovingProbes m)
    (hχ : OnSegment χ φ ψ) (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (t : Timing v)
    (hz : Tendsto (fun p : ℕ × ℕ => zeroMode (v p.2) (p.1+1)) rareIteratedLimit (𝓝 c)) :
    Average v (show (0:ℝ) < 1/4 by norm_num) c := by
  intro k
  obtain ⟨C,N,hC,hc⟩ := Mark.segment_shape W φ ψ m h hmv L B
  obtain ⟨z₀,_⟩ := (Eventually.of_forall (f := ae (supply P)) fun _ => trivial).exists
  let w := Alarm.windows v (fun _ => z₀)
  have hp : Tendsto (fun n => (w n).L) atTop atTop := by
    simpa only [one_div] using Visit.period hlen (fun n => (hor n).high)
  let a := Direct.cleanScale hp
  have hm := (tendsto_nhdsWithin_iff.mp (relative_limit t)).1
  let E := TestingScale.energy k
  have hh := ((hm.pow 2).const_mul C).mul_const (2*‖k.asLp‖ * E)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] at hh
  have hlim := hz.mul_const (‖k.asLp‖^2)
  let X (p : ℕ × ℕ) :=
    ∫ z, (v p.2).markedAt (p.1+1) (show (0:ℝ) < 1/4 by norm_num) k.asLp z ∂supply P
  let Y (p : ℕ × ℕ) := zeroMode (v p.2) (p.1+1) * ‖k.asLp‖^2
  suffices hh₀ : Tendsto (fun p => X p - Y p) rareIteratedLimit (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using hh₀.add (show Tendsto Y _ _ from hlim)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [iterated_second.eventually (hlen.eventually_ge_atTop N),
    iterated_second.eventually (a.ready k),
    iterated_second.eventually (eventually_support_subset_rareCenteredOpenCell hp k)]
    with p hn hk hs
  obtain ⟨f,hf,hk,_,he⟩ := hk
  let n := p.2
  let d := p.1+1
  let b := v n
  let s := w n
  have hb : 0 < b.time := b.p.r.pos _
  have hn₂ : ‖(f:UnitTorusL2)‖^2 = ‖k.asLp‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    calc
      _ = ⟪(w p.2).view.adjoint k.asLp,(f:UnitTorusL2)⟫_ℝ := congrArg (fun u =>
        ⟪u,(f:UnitTorusL2)⟫_ℝ) hf
      _ = _ := by rw [ContinuousLinearMap.adjoint_inner_left,hk]
  have hn₁ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn₂
  have hj : b.j-d ≤ (full b).k := Nat.sub_le _ _
  have hα : (0:ℝ) < 1/4 := by norm_num
  have ht := mul_pos hα (b.stamp_pos d)
  let T := torusFourierHeat (L := 1) _ ht.le
  have hx : Scan.top b d ∈ Icc ((full b).logRadius (b.j-d)) ((full b).logRadius (b.j-d+1)) :=
    right_mem_Icc.mpr ((full b).ordered _ hj)
  obtain ⟨tₛ,htₛ,heqξ⟩ := hχ n
  have hor' := hor n
  rw [heqξ] at hor'
  have h₀ := hc htₛ hor' hn (full b) _ hj _ hx ht (by rw [Scan.top_time]) f (s.testC k)
    (by rw [hf]; exact s.test_lift k hs)
  dsimp only at h₀
  have heq (z : Space Ω) : b.markedAt d hα k.asLp z =
      (⟪T f,J (full b) (b.j-d) (Scan.top b d) z (T f)⟫_ℂ).re :=
    test_entry (hor n) d hα z₀ f k hf z
  change |(∫ z, b.markedAt d hα k.asLp z ∂supply P) - zeroMode b d * ‖k.asLp‖^2| ≤ _
  simp_rw [heq]
  rw [Scan.top_time,hn₂,hn₁] at h₀
  refine h₀.trans ?_
  change b.time * ‖bareDomainOperator 1 f‖ ≤ E at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*‖k.asLp‖)) (by positivity : 0 ≤ C*(b.relative d)^2))
  rw [Visit.relative,Real.sq_sqrt (div_nonneg (b.p.r.pos _).le hb.le)]
  unfold Visit.stamp
  exact le_of_eq (by field_simp; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMeanLimitN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

variable {a z₁ f c : ℝ}

theorem vary_point_oscillation (h : m.Profiles) (hmv : MovingProbes m)
    (hχ : OnSegment χ φ ψ) (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f)
    (hp : PointEstimates v f z₁ a) (d : ℕ) :
    Tendsto (fun n => zeroMode (v n) d - zeroMode (v n) 0) atTop (𝓝 0) := by
  obtain ⟨K,C,N,hK,hC,hc⟩ := Mark.segment_slow (L := L) (B := B) W φ ψ m h hz₁ hu ha hf
  obtain ⟨D,M,hD,hd⟩ := jump_slow q
  let A := max C D
  have he := (billJ_small.comp hlen).const_mul A
  have hh := (he.add he).const_mul (d:ℝ)
  rw [mul_zero,add_zero,mul_zero] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [hlen.eventually_ge_atTop N,hlen.eventually_ge_atTop M,
    hlen.eventually_ge_atTop 1,hp _ hK] with n hn hm ht hh
  obtain ⟨tₛ,htₛ,heq⟩ := hχ n
  have hor' := hor n
  rw [heq] at hor'
  have hb := billJ_nonneg ht
  have h₀ : 0 ≤ A := hC.trans (le_max_left _ _)
  apply previous (mul_nonneg h₀ hb)
  · intro j hj r
    refine meanJ_arc r (hor n) hj (mul_nonneg h₀ hb) ?_
    intro x hx
    exact (hc htₛ hor' hn r j hj x hx (hh j hj x hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
  · intro j hj r
    exact (hd r (hor n) hmv hm hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)

theorem vary_from_zeroMode (h : m.Profiles) (hmv : MovingProbes m)
    (hχ : OnSegment χ φ ψ) (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f)
    (hp : PointEstimates v f z₁ a) (t : Timing v)
    (hz : Tendsto (fun n => zeroMode (v n) 0) atTop (𝓝 c)) :
    Average v (show (0:ℝ) < 1/4 by norm_num) c := by
  refine Mark.vary_profile h hmv hχ hor hlen t ?_
  refine tendsto_rareIteratedLimit_of_fixed_limits (b := fun _ => c) ?_ tendsto_const_nhds
  intro d
  have hh := (vary_point_oscillation h hmv hχ hor hlen hz₁ hu ha hf hp (d+1)).add hz
  simpa only [sub_add_cancel,zero_add] using hh

end Critical.Shield.Alarm.OffBall.Source.Mark
end
