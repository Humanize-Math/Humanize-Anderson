import PaperAlignment.ShapeMasksIdentified

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMarkedState : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable (x : Series v z)

theorem vary_state_limit (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : Matrices v) {α : ℝ} (ha : 0 ≤ α) (k : RareWeakPDETest) :
    Tendsto (fun p => x.perturbed ha k.asLp p - x.pastLift k.asLp p)
      rareIteratedLimit (𝓝 0) := by
  let D := 10*q.setup.δ
  let a := x.testing hp hj 1 ha
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have ht : Tendsto (fun p => (2+α)/D *
      (a.τ p/(windows v z p.2).t * TestingScale.energy k)) rareIteratedLimit (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (a.small.mul_const (TestingScale.energy k)).const_mul ((2+α)/D)
  suffices hh : Tendsto (fun p => x.perturbed ha k.asLp p - x.pastFree k.asLp p)
      rareIteratedLimit (𝓝 0) by
    simpa only [sub_add_sub_cancel,zero_add] using hh.add (x.input_limit hj hp hg k)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((iterated_second.eventually (a.ready k)).mono fun p h => ?_) ht
  obtain ⟨u,hu,_,_,hb⟩ := h
  let y := (x.track p.2).medium (p.1+1)
  obtain ⟨G,hG,hk,_⟩ := (hr p.2).reference ((v p.2).j-(p.1+1))
  have hi := y.intensity hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha u
  rw [hu] at hi
  unfold perturbed pastFree
  dsimp only
  rw [← Track.inverse_medium]
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he : a.τ p = ((x.track p.2).level (p.1+1)).s := by
    change ((x.track p.2).level (1+p.1)).s = _
    rw [add_comm]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (div_nonneg y.step.pos.le (windows v z p.2).pos.le))
  have hh := (windows v z p.2).pos
  rw [← mul_assoc,div_mul_cancel₀ _ hh.ne']

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMarkedDense : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable (x : Series v z)

variable {x} {J : ℝ} (a : x.Marked J)

theorem Marked.vary_compact (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : Matrices v) (k : RareWeakPDETest) :
    Tendsto (fun j => Real.sqrt (x.mark k.asLp j)) atTop
      (𝓝 (Real.sqrt a.μ * ‖k.asLp‖)) := by
  have h : Tendsto (fun p => ‖x.perturbed a.pos k.asLp p‖) rareIteratedLimit
      (𝓝 (Real.sqrt a.μ * ‖k.asLp‖)) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul a.nonnegative]
      using (a.tests k).sqrt
  have hh : Tendsto (fun p => ‖x.pastLift k.asLp p‖) rareIteratedLimit
      (𝓝 (Real.sqrt a.μ * ‖k.asLp‖)) := by
    refine h.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_)
      (show Tendsto (fun p => ‖x.perturbed a.pos k.asLp p-x.pastLift k.asLp p‖)
        rareIteratedLimit (𝓝 0) by simpa using (x.vary_state_limit hr hj hp hg a.pos k).norm))
    rw [Real.dist_eq]
    exact abs_norm_sub_norm_le _ _
  exact iterated_outer (x.marked_norm k.asLp) hh

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMarkedFull : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable {x : Series v z} {J : ℝ} (a : x.Marked J)

theorem Marked.vary_dense (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : Matrices v) (f : EuclideanRealL2) :
    Tendsto (fun j => Real.sqrt (x.mark f j)) atTop (𝓝 (Real.sqrt a.μ * ‖f‖)) := by
  let C := (10*q.setup.δ)⁻¹
  have hc : 0 < C := inv_pos.mpr (mul_pos (by norm_num) q.setup.pos)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < C + Real.sqrt a.μ := add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg _)
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f
    (div_pos (half_pos hε) hd)
  rw [dist_eq_norm,lt_div_iff₀ hd,mul_comm,add_mul] at hk
  filter_upwards [Metric.tendsto_nhds.mp (a.vary_compact hr hj hp hg k) _ (half_pos hε)] with j hj'
  have hu : dist (Real.sqrt (x.mark f j)) (Real.sqrt (x.mark k.asLp j)) ≤
      C * ‖f-k.asLp‖ := by
    rw [Real.dist_eq]
    exact x.mark_change hj f k.asLp j
  have hv : dist (Real.sqrt a.μ * ‖k.asLp‖) (Real.sqrt a.μ * ‖f‖) ≤
      Real.sqrt a.μ * ‖f-k.asLp‖ := by
    rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)
  have he := dist_triangle (Real.sqrt (x.mark f j)) (Real.sqrt (x.mark k.asLp j))
    (Real.sqrt a.μ * ‖f‖)
  have he' := dist_triangle (Real.sqrt (x.mark k.asLp j)) (Real.sqrt a.μ * ‖k.asLp‖)
    (Real.sqrt a.μ * ‖f‖)
  linarith only [hu,hv,he,he',hj',hk]

theorem Marked.vary_limit (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : Matrices v) (f : EuclideanRealL2) :
    Tendsto (x.mark f) atTop (𝓝 (a.μ * ‖f‖^2)) := by
  have he := (a.vary_dense hr hj hp hg f).pow 2
  simp only [Real.sq_sqrt (x.mark_nonneg f _),mul_pow,Real.sq_sqrt a.nonnegative] at he
  exact he

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMorreyScale : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


private theorem vary_toll_bound {p : Course (Space Ω) m}
    (hr : p.Origin W φ L B) (hl : 2 ≤ p.i.length) :
    p.toll ≤ q.setup.loss.K * (256*q.setup.M)/p.i.length := by
  let l := p.i.length
  have h : 0 < l := p.i.length_pos
  have hm := q.setup.nonneg
  have hk : 0 ≤ q.setup.loss.K := by
    refine le_trans ?_ q.setup.capacity
    have hg := Real.log_pos (show 1 < 1+q.setup.g by linarith only [q.setup.ratio])
    positivity
  have hc : (p.r.k:ℝ) ≤ q.setup.loss.K*l :=
    p.r.count.trans (mul_le_mul_of_nonneg_left hr.start.low hk)
  have he : l/2 ≤ (⌊l⌋₊:ℝ) := by
    change 2 ≤ l at hl
    linarith only [hl,Nat.lt_floor_add_one l]
  refine (mul_le_mul hc (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 64*q.setup.M) (by positivity : 0 < (l/2)^2)
    (pow_le_pow_left₀ (by positivity) he 2)) (by positivity) (by positivity)).trans_eq ?_
  change _ = _ / l
  field_simp
  ring

theorem vary_toll_small (hr : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop) :
    Tendsto (fun n => (v n).p.toll) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => q.setup.loss.K*(256*q.setup.M)/length v n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  refine squeeze_zero' (.of_forall fun _ => Course.toll_nonneg _) ?_ hu
  filter_upwards [hl.eventually (eventually_ge_atTop 2)] with n hn
  exact vary_toll_bound (hr n) hn

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMorrey : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


private theorem vary_translate_mass (z y : UnitTorus) (r : ℝ) (u : UnitTorusL2) :
    torusLocalMass (unitGaugeCube y r 1) (torusTranslationIsometry (-z) u) =
      torusLocalMass (unitGaugeCube (y+z) r 1) u := by
  rw [torusLocalMass,torusLocalMass,← integral_indicator (measurableSet_unitGaugeCube _ _ _),
    ← integral_indicator (measurableSet_unitGaugeCube _ _ _)]
  conv_rhs => rw [← integral_add_right_eq_self (μ := (volume : Measure UnitTorus)) _ z]
  apply integral_congr_ae
  filter_upwards [torusTranslationIsometry_coe (-z) u] with x hx
  have he : x+z ∈ unitGaugeCube (y+z) r 1 ↔ x ∈ unitGaugeCube y r 1 := by
    change (∀ j, unitCutoffGauge (y+z) r (x+z) j ≤ 1) ↔ (∀ j, unitCutoffGauge y r x j ≤ 1)
    simp only [unitCutoffGauge_eq_sin_dist,Pi.add_apply,dist_add_right]
  rw [sub_neg_eq_add] at hx
  by_cases h : x ∈ unitGaugeCube y r 1
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (he.mpr h),hx]
  · rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (mt he.mp h)]

namespace Series
variable (x : Series v z)

private theorem vary_time_cap {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (d : ℕ)
    (hh : 2*(R*s)^2 = ((1+q.setup.g)^d)⁻¹) (j n : ℕ) :
    2*(R*(s*(1/2:ℝ)^j/(windows v z n).L))^2 ≤ ((x.track n).level d).s := by
  let w := windows v z n
  have hw : 0 < w.L := w.lpos
  have hu : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine le_trans ?_ ((x.track n).bottom d)
  change 2*(R*(s*(1/2:ℝ)^j/w.L))^2 ≤ ((1+q.setup.g)^d)⁻¹*w.t
  calc
    _ ≤ 2*(R*(s*1/w.L))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hs.le) hw.le) hR.le) _) (by norm_num)
    _ = _ := by rw [← hh,← w.inv_sq]; ring

theorem vary_dyadic_mass (hr : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (d : ℕ) (f : EuclideanRealL2) :
    ∃ s M q : ℝ, 0 < s ∧ 0 ≤ M ∧ 1/2 ≤ q ∧ q < 1 ∧ ∀ j : ℕ, ∀ᶠ n in atTop, ∀ y,
      torusLocalMass (unitGaugeCube y (s*(1/2:ℝ)^j/(windows v z n).L) 1)
        ((x.track n).u d f:UnitTorusL2) ≤ M*q^j := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period hl (fun n => (hr n).high)
  obtain ⟨R,c,hR,hc,hLoc⟩ := Morrey.local_gap (mul_pos (by norm_num : (0:ℝ)<5) q.setup.pos)
  have hg := q.setup.ratio
  let s := Real.sqrt (((1+q.setup.g)^d)⁻¹/2)/R
  have hs : 0 < s := by dsimp [s]; positivity
  have hh : 2*(R*s)^2 = ((1+q.setup.g)^d)⁻¹ := by
    dsimp [s]
    rw [mul_div_cancel₀ _ hR.ne',Real.sq_sqrt (by positivity)]
    ring
  have hGap (j : ℕ) : ∀ᶠ n in atTop, Morrey.LocalGap ((x.track n).level d).A
      (s*(1/2:ℝ)^j/(windows v z n).L) c := by
    have hu : Tendsto (fun n => R*(s*(1/2:ℝ)^j/(windows v z n).L)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := s*(1/2:ℝ)^j) |>.div_atTop hp).const_mul R
    have hv := hu.const_mul (2*Real.pi)
    rw [mul_zero] at hv
    filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one),
      hv.eventually (gt_mem_nhds zero_lt_one)] with n hn hm
    have hi := (windows v z n).lpos
    refine hLoc (a := (v n).p.a) (by positivity) hn.le hm.le ?_
    rw [show 2*(5*q.setup.δ) = 10*q.setup.δ by ring]
    exact (x.track n).preceding d (hr n) (by positivity) (x.vary_time_cap hR hs d hh j n)
  obtain ⟨M,q,hM,hq,hq',hu⟩ := Morrey.dyadic (u := fun n => (x.track n).u d f) hs hc
    (fun n => (windows v z n).lpos) (fun n => (v n).p.toll_nonneg) (vary_toll_small hr hl)
    (fun n => (x.track n).decomposed d (hr n)) hGap (x.bound d f)
    (fun n => (x.track n).source_bound d f)
  exact ⟨s,M,q,hs,hM,hq,hq',hu⟩

theorem vary_morrey_uniform (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hl : Tendsto (length v) atTop atTop) (d : ℕ) (f : EuclideanRealL2) :
    ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1/2 ∧ 0 ≤ C ∧
      (∀ y : Coordinates 4, ∀ r > 0, (∫ t in Metric.closedBall y r, (x.R d f t)^2) ≤ C*r^(2*ω)) ∧
      ∀ r > 0, ∀ᶠ n in atTop, ∀ y : Coordinates 4,
        (∫ t in Metric.closedBall y r,
          ((windows v z n).view ((x.track n).u d f) t)^2) ≤ C*r^(2*ω) := by
  obtain ⟨s,M,q',hs,hM,hq,hq',hu⟩ := x.vary_dyadic_mass hr hl d f
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period hl (fun n => (hr n).high)
  refine exists_rareMorrey_of_dyadic_physical_mass_uniform
    (fun n => (windows v z n).L) (fun n => ⟨(windows v z n).lpos⟩) hp
    (fun n => torusTranslationIsometry (-(windows v z n).z) ((x.track n).u d f)) (x.R d f)
    (B := (10*q.setup.δ)⁻¹ * ‖f‖) hs hM ?_ hq hq' (fun k => (x.limits d).weak k f) ?_
  · intro n
    rw [LinearIsometryEquiv.norm_map]
    exact x.bound d f n
  · intro j
    filter_upwards [hu j] with n hn
    intro y
    rw [vary_translate_mass]
    exact hn _

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryLocalPassage : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

private theorem vary_end_equation {u w b c f : ℝ} {D L B V F E : ℕ × ℕ → ℝ}
    (hD : Tendsto D rareIteratedLimit (𝓝 u)) (hL : Tendsto L rareIteratedLimit (𝓝 w))
    (hB : Tendsto B branch (𝓝 b)) (hV : Tendsto V rareIteratedLimit (𝓝 c))
    (hF : Tendsto F rareIteratedLimit (𝓝 f)) (hE : Tendsto E rareIteratedLimit (𝓝 0))
    (he : ∀ p, D p + L p = F p - B p + V p + E p) :
    u+w-c+b=f := by
  have ha := (((hF.mono_left finer).sub hB).add (hV.mono_left finer)).add (hE.mono_left finer)
  have hh := tendsto_nhds_unique (((hD.add hL).mono_left finer).congr' (.of_forall he)) ha
  linarith only [hh]


namespace Series
variable (x : Series v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (raw : Bool)

variable {x d f a raw} {b : Sparse W v z}

theorem LocalTests.vary_solution (r : x.LocalTests d f a raw b h)
    (hT : TalentiSharpSobolev4) (hr : ∀ n, (v n).p.Origin W (χ n) L B) (hg : Matrices v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Nonempty (Solution h (x.R d f) f hs) := by
  obtain ⟨c,hc⟩ := r.factor.limit (x.R d f)
  have he : c.Tested (x.R d f) h f hs := by
    intro k
    have hu (i : ℕ) : Tendsto (x.cost d f a raw k i) branch
        (𝓝 (c.charge (x.R d f) k i)) := by
      have hh := ((r.changes k i).mono_left finer).add (hc k i)
      simpa only [sub_add_cancel,zero_add] using hh
    refine vary_end_equation (x.test_kinetic hg a d f k) (x.test_correction hg a d f k hs ht)
      (dominated_branch hu (r.bound k)) (r.potential k) (a.forcing k f) (r.defect k) ?_
    intro p
    exact (x.track p.2).test d p.1 f raw (hr p.2) (a.test k p)
  obtain ⟨ω,M,hω,hu,hM,hc,_⟩ := x.vary_morrey_uniform hr b.large d f
  let t := c.cells he hω (by linarith only [hu]) hM (fun y _ => hc y _)
  exact t.solution hT he

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskSolution : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable (x : Series v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (raw : Bool)

variable {x d f a raw}

theorem vary_cost_half (x : Series v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (raw : Bool)
    (hr : ∀ n, (v n).p.Origin W (χ n) L B) (b : Sparse W v z)
    (k : RareWeakPDETest) (i : ℕ) (p : ℕ × ℕ) :
    let T := (v p.2).half W (b.regular p.2) (z p.2) (d+i)
    x.cost d f a raw k i p = ⟪T (x.distorted d a raw p k.asLp),
      T (((x.track p.2).u d f):UnitTorusL2)⟫_ℝ := by
  dsimp only
  rw [x.distorted_test,(v p.2).half_pair (b.regular p.2) (hr p.2)]
  rfl

def Moving.vary_localTests (r : x.Moving d f a raw h)
    (hr : ∀ n, (v n).p.Origin W (χ n) L B) (b : Sparse W v z) :
    x.LocalTests d f a raw b h where
  factor := r.toMobile.factors b
  potential := r.potential
  defect := r.defect
  bound := r.bound
  changes := by
    intro k i
    let T (p : ℕ × ℕ) := (v p.2).half W (b.regular p.2) (z p.2) (d+i)
    let g (p : ℕ × ℕ) := ((x.track p.2).u d f:UnitTorusL2) -
      x.distorted d a raw p (x.R d f)
    let y := r.toMobile.factors b
    have hu : Tendsto (fun p => T p (g p)) rareIteratedLimit (𝓝 0) :=
      b.half_zero (d+i) r.strong
    have he := hu.norm.const_mul (y.K/(shrink q*shrink q^(d+i))*‖k.asLp‖)
    rw [norm_zero,mul_zero] at he
    have ht : Tendsto (fun p => ⟪y.V i p k.asLp,T p (g p)⟫_ℝ)
        rareIteratedLimit (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (.of_forall fun _ => norm_nonneg _) ((y.size i).mono fun p hp => ?_) he)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((y.V i p).le_of_opNorm_le hp _) (norm_nonneg _))
    apply ht.congr
    intro p
    dsimp only [g]
    rw [x.vary_cost_half d f a raw hr b,map_sub,inner_sub_right]
    rfl

theorem Moving.vary_solution (r : x.Moving d f a raw h)
    (hT : TalentiSharpSobolev4) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (b : Sparse W v z) (hg : Matrices v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Nonempty (Solution h (x.R d f) f hs) :=
  (r.vary_localTests hr b).vary_solution hT hr hg hs ht

end Series
end Critical.Shield.Alarm
end
