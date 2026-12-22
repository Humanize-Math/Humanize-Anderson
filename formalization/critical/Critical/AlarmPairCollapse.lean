import Critical.AlarmPairProduct

/-! Collapse all endpoints to the first one. Stationarity gives
exact cancellation of this term for the mean-zero residual. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.PairHeat
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairCollapseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairCollapseProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {I : Type} [Fintype I] {t w C D W κ r : ℝ} {F : Ends I → ℂ}

theorem anchor_zero (p : Price κ w W F) (h : (∫ y, F y) = 0)
    (i : I × Bool) {G : UnitTorus → ℂ} (hg : Continuous G) :
    (∫ z, F z * G (z i)) = 0 := by
  letI : BorelSpace (Ends I) := ends_borel
  let M (z : Ends I) := F z * G (z i)
  let A (a : UnitTorus) (z : Ends I) := F z * G (z i+a)
  have he (a : UnitTorus) : (∫ z, A a z) = ∫ z, M z := by
    have hs : MeasurePreserving (fun z : Ends I => fun j => z j+a)
        (volume : Measure (Ends I)) volume := by
      rw [volume_pi]
      exact measurePreserving_pi (fun _ : I × Bool => (volume : Measure UnitTorus))
        (fun _ => volume) (fun _ => measurePreserving_add_right volume a)
    refine Eq.trans ?_ (MeasurePreserving.integral_comp'
      (f := MeasurableEquiv.addRight (show Ends I from fun _ => a)) hs M)
    apply integral_congr_ae
    filter_upwards with z
    change A a z = F (fun j => z j+a) * G (z i+a)
    rw [p.stationary]
  have hc : Continuous (uncurry A) :=
    (p.cont.comp continuous_snd).mul (hg.comp
      (((continuous_apply i).comp continuous_snd).add continuous_fst))
  have hi : (∫ z, M z) = ∫ a, ∫ z, A a z := by
    simp only [he,integral_const,measureReal_univ_eq_one,one_smul]
  refine hi.trans ?_
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [A,integral_const_mul,integral_add_left_eq_self,integral_mul_const,h,zero_mul]

def sent (t : ℝ) (F : Ends I → ℂ) (z : Ends I) := ∫ y, channel t z y * F y

theorem channel_second (ht : 0 < t) (x : Ends I) : Continuous (channel t x) :=
  continuous_finset_prod _ fun i _ =>
    (physicalHeatKernelContinuous _ ht).continuous.comp
      ((continuous_const (y := x i)).prodMk (continuous_apply i))

theorem sent_cancel (ht : 0 < t) (p : Price κ w W F) (h : (∫ y, F y) = 0)
    (i : I × Bool) (x : Ends I) :
    sent t F x = ∫ y, (channel t x y-channel t x (fun _ => y i))*F y := by
  letI : BorelSpace (Ends I) := ends_borel
  have ha : Continuous (channel t x) :=
    channel_second ht x
  have hb : Continuous (fun u : UnitTorus => channel t x (fun _ => u)) :=
    ha.comp (continuous_pi fun _ => continuous_id)
  have hh : (∫ y, channel t x (fun _ => y i)*F y) = 0 := by
    simp_rw [mul_comm _ (F _)]
    exact anchor_zero p h i hb
  simp_rw [sub_mul]
  have hi : Integrable (fun y => channel t x y*F y) volume :=
    (ha.mul p.cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun y => channel t x (fun _ => y i)*F y) volume :=
    ((hb.comp (continuous_apply i)).mul p.cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi hj,hh,sub_zero]
  rfl

theorem collapse_bound (hk : 0 < κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w r W : ℝ}, 0 < w → 0 < r → r ≤ 1 →
    ∀ {F : Ends (Fin 2) → ℂ}, Price κ w W F → (∫ y, F y) = 0 →
    (∫ x, ‖sent (1/16*r^2) F x‖) ≤ B*(w/r)*W := by
  obtain ⟨C,hC,hc⟩ := leg_difference
  let B := C/κ
  have hB : 0 ≤ B := div_nonneg hC hk.le
  refine ⟨B,hB,?_⟩
  intro w r W hw hr hu F p h
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  let i : Fin 2 × Bool := (0,false)
  let t : ℝ := 1/16*r^2
  have ht : 0 < t := by unfold t; positivity
  let A (x y : Ends (Fin 2)) := ‖(channel t x y-channel t x (fun _ => y i))*F y‖
  have ha : Continuous (uncurry A) :=
    (((channel_cont ht).sub ((channel_cont ht).comp (continuous_fst.prodMk
      (continuous_pi fun _ => (continuous_apply i).comp continuous_snd)))).mul
        (p.cont.comp continuous_snd)).norm
  have hi := ha.integrable_of_hasCompactSupport
    (μ := (volume : Measure (Ends (Fin 2))).prod volume)
    (HasCompactSupport.of_compactSpace _)
  have h₁ (x) : ‖sent t F x‖ ≤ ∫ y, A x y := by
    rw [sent_cancel ht p h i]
    exact norm_integral_le_integral_norm _
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_left (.of_forall h₁)).trans ?_
  change (∫ x, ∫ y, A x y) ≤ _
  rw [integral_integral_swap hi]
  have hg := (weighed_cont (κ := κ) (w := w) p.cont).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p.pay
    (by positivity : 0 ≤ B*(w/r)))
  rw [← integral_const_mul]
  refine integral_mono hi.integral_prod_right (hg.const_mul _) ?_
  intro y
  change (∫ x, A x y) ≤ B*(w/r)*weighed κ w F y
  have hy := extent_nonneg y
  have hu' := channel_move ht (y i) (by positivity : 0 ≤ C*(extent y/r))
    Finset.univ y (fun _ hu => (hu (Finset.mem_univ _)).elim) (fun j =>
      (hc hr hu (y j) (y i)).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (extent_dist y j i) hr.le) hC))
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hu'
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hu'
  simp only [A,norm_mul,integral_mul_const,weighed]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (hu'.trans ?_) (norm_nonneg _)
  have he := (le_add_of_nonneg_right (zero_le_one' ℝ)).trans (Real.add_one_le_exp (4*κ*(extent y/w)))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ B*(w/r)))
  unfold B
  field_simp
  ring

end Critical.Shield.Alarm.Mass.Force.PairHeat
