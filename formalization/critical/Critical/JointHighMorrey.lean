import Critical.JointHighResponse

/-! No concentration of the lifted resolvent mass, uniformly along
varying partial arcs. The dyadic contraction uses only earlier gaps
and the deterministic second-moment toll of the painted kernels. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Point.High Set

variable {K : ℝ} {v : ℕ → Look Ω m} {ω : ℕ → Space Ω} {R : Point.High.Inverse}

private theorem toll_bound {p : Course (Space Ω) m}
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


private theorem translate_mass (z y : UnitTorus) (r : ℝ) (u : UnitTorusL2) :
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


private theorem toll (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) :
    Tendsto (fun n => (v n).a.toll) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => q.setup.loss.K*(256*q.setup.M)/(v n).N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  refine squeeze_zero' (.of_forall fun _ => Course.toll_nonneg _) ?_ hu
  filter_upwards [hN.eventually (eventually_ge_atTop 2)] with n hn
  exact toll_bound (h n).record.origin hn

theorem dyadic_mass (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) (ω : ℕ → Space Ω) (f : EuclideanRealL2) :
    ∃ s M q : ℝ, 0 < s ∧ 0 ≤ M ∧ 1/2 ≤ q ∧ q < 1 ∧ ∀ j : ℕ, ∀ᶠ n in atTop, ∀ y,
      torusLocalMass (unitGaugeCube y (s*(1/2:ℝ)^j/((v n).window (ω n)).L) 1)
        ((h n).response (ω n) f:UnitTorusL2) ≤ M*q^j := by
  have hp := period h hN ω
  obtain ⟨A,c,hA,hc,hLoc⟩ := Morrey.local_gap (mul_pos (by norm_num : (0:ℝ)<5) q.setup.pos)
  let s := 1/2/A
  have hs : 0 < s := by dsimp [s]; positivity
  have hh : 2*(A*s)^2 ≤ 1 := by
    dsimp [s]
    rw [mul_div_cancel₀ _ hA.ne']
    norm_num
  have hGap (j : ℕ) : ∀ᶠ n in atTop,
      Morrey.LocalGap (((v n).a.pre (v n).j).A (ω n))
        (s*(1/2:ℝ)^j/((v n).window (ω n)).L) c := by
    have hu : Tendsto (fun n => A*(s*(1/2:ℝ)^j/((v n).window (ω n)).L)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := s*(1/2:ℝ)^j) |>.div_atTop hp).const_mul A
    have hv := hu.const_mul (2*Real.pi)
    rw [mul_zero] at hv
    filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one),
      hv.eventually (gt_mem_nhds zero_lt_one)] with n hn hm
    have hi := ((v n).window (ω n)).lpos
    refine hLoc (a := (v n).a.a) (by positivity) hn.le hm.le ?_
    rw [show 2*(5*q.setup.δ) = 10*q.setup.δ by ring]
    apply (h n).lower (ω n) (by positivity)
    have h₀ : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc
      _ ≤ 2*(A*(s*1/((v n).window (ω n)).L))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h₀ hs.le) hi.le) hA.le) _) (by norm_num)
      _ = 2*(A*s)^2 * radiusTime (v n).x := by rw [length_eq,radiusTime,div_inv_eq_mul]; ring
      _ ≤ _ := mul_le_of_le_one_left (Mass.pos _).le hh
  obtain ⟨M,q,hM,hq,hq',hu⟩ := Morrey.dyadic (u := fun n => (h n).response (ω n) f) hs hc
    (fun n => ((v n).window (ω n)).lpos) (fun n => (v n).a.toll_nonneg) (toll h hN)
    (fun n => (h n).record.origin.decomposed (ω n) _ (h n).level) hGap
    (fun n => (h n).bound (ω n) f) (fun n => (h n).source (ω n) f)
  exact ⟨s,M,q,hs,hM,hq,hq',hu⟩

theorem Limits.morrey (hl : Limits v ω R)
    (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) (f : EuclideanRealL2) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ C ∧
      ∀ (y : Coordinates 4) {t : ℝ}, 0 < t →
        (∫ x in Metric.closedBall y t, (R f x)^2) ≤ C*t^(2*r) := by
  obtain ⟨s,M,q',hs,hM,hq,hq',hu⟩ := dyadic_mass h hN ω f
  let w n := (v n).window (ω n)
  have hZ := exists_rareMorrey_of_dyadic_physical_mass_uniform
    (fun n => (w n).L) (fun n => ⟨(w n).lpos⟩) (period h hN ω)
    (fun n => torusTranslationIsometry (-(w n).z) ((h n).response (ω n) f)) (R f)
    (B := β⁻¹ * ‖f‖) hs hM
    (fun n => by rw [LinearIsometryEquiv.norm_map]; exact (h n).bound (ω n) f)
    hq hq' (hl.response h f) (fun j => by
      filter_upwards [hu j] with n hn
      intro y
      rw [translate_mass]
      exact hn _)
  obtain ⟨r,C,hr,hr',hC,hc,_⟩ := hZ
  exact ⟨r,C,hr,by linarith only [hr'],hC,fun y _ => hc y _⟩

end PointCut.Look
end Critical.Shield.Method
