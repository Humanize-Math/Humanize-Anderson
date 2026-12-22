import Critical.ScoreNoiseRecord

/-!
# Triangular Gaussian change of variables

In the original law, add the current predictable mean to each white
noise, in chronological order. In the fixed coordinates, multiply
the density by the product of the Cameron–Martin factors. The laws
of the entire observed records, including the anchor, agree.
-/
noncomputable section
namespace Critical.ScoreNoise.Protocol
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {T I : Type*} [MeasurableSpace T] {j n : ℕ} {R : ℝ}
  {P : ProbabilityMeasure T} {v : ℝ≥0}
  (d : Protocol I n R)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T))

def transition (C : State I (j+1) → ℝ≥0∞) (s : State I j) (y : T) :=
  C (append s (translate W (d.test j) (d.m j s) y))

theorem transition_measurable (hj : j < n) {C : State I (j+1) → ℝ≥0∞}
    (hc : Measurable C) : Measurable (Function.uncurry (d.transition W C)) :=
  hc.comp (measurable_append.comp (measurable_fst.prodMk
    ((translate_measurable W (d.test j)).comp
      (((d.mean j hj).comp measurable_fst).prodMk measurable_snd))))

theorem one_step {C : State I (j+1) → ℝ≥0∞} (hc : Measurable C) (s : State I j) :
    (∫⁻ y, d.transition W C s y ∂(P : Measure T)) =
      ∫⁻ y, ENNReal.ofReal (shift W (d.m j s) y) * C (append s (observe W (d.test j) y))
        ∂(P : Measure T) := by
  have hm : Measurable (fun x => C (append s x)) :=
    hc.comp (measurable_append.comp (measurable_const.prodMk measurable_id))
  have ht : Measurable (translate W (d.test j) (d.m j s)) :=
    (translate_measurable W _).comp (measurable_const.prodMk measurable_id)
  have ho := observe_measurable W (d.test j)
  unfold transition
  rw [← lintegral_map hm ht,← translation W,lintegral_map hm ho,tilt]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_shift W (d.m j s)).ennreal_ofReal
    (hm.comp ho)

abbrev base (P : ProbabilityMeasure T) (v : ℝ≥0) : Measure (Space T) :=
  (Seed.product P : Measure (ℕ → T)).prod (gaussianReal 0 v)

variable (hv : v ≠ 0)

theorem change_prefix (hj : j ≤ n) {C : State I j → ℝ≥0∞} (hc : Measurable C) :
    (∫⁻ z, C (d.displaced W j z) ∂base P v) =
      ∫⁻ z, weight ((d.line W).run W hv).D (j+1) z * C (d.fixed W j z) ∂base P v := by
  let p := (d.line W).run W hv
  induction j with
  | zero =>
    apply lintegral_congr
    intro z
    rw [weight,Finset.prod_range_one,Process.D,one_mul,displaced]
  | succ j ih =>
    let M (s : State I j) := ∫⁻ y, d.transition W C s y ∂(P : Measure T)
    have ht := d.transition_measurable W hj hc
    have hm : Measurable M := ht.lintegral_prod_right'
    have hs := d.displaced_measurable W (Nat.le_of_succ_le hj)
    have h₁ := (layer P v j).integrate hs (Function.uncurry (d.transition W C)) ht
    refine h₁.trans ((ih (Nat.le_of_succ_le hj) hm).trans ?_)
    let H (z : (ℝ≥0∞ × State I j) × T) :=
      z.1.1 * (ENNReal.ofReal (shift W (d.m j z.1.2) z.2) *
        C (append z.1.2 (observe W (d.test j) z.2)))
    have mh : Measurable H := by
      have mm : Measurable (fun z : (ℝ≥0∞ × State I j) × T => d.m j z.1.2) :=
        (d.mean j hj).comp measurable_fst.snd
      have mw : Measurable (fun z : (ℝ≥0∞ × State I j) × T => shift W (d.m j z.1.2) z.2) :=
        (((pair_measurable W).comp (mm.prodMk measurable_snd)).sub
          ((mm.norm.pow_const 2).div_const _)).exp
      exact measurable_fst.fst.mul (mw.ennreal_ofReal.mul
        (hc.comp (measurable_append.comp (measurable_fst.snd.prodMk
          ((observe_measurable W (d.test j)).comp measurable_snd)))))
    have mw : Measurable[history T (j+1)] (weight p.D (j+1)) :=
      p.steps.measurable_weight (Nat.succ_le_succ (Nat.le_of_succ_le hj))
    have h₂ := (layer P v j).integrate (mw.prodMk (d.fixed_measurable W j)) H mh
    refine Eq.trans ?_ (h₂.symm.trans ?_)
    · apply lintegral_congr
      intro z
      let s := d.fixed W j z
      have hk : Measurable (fun y =>
          ENNReal.ofReal (shift W (d.m j s) y) * C (append s (observe W (d.test j) y))) :=
        (measurable_shift W _).ennreal_ofReal.mul (hc.comp
          (measurable_append.comp (measurable_const.prodMk (observe_measurable W _))))
      change weight p.D (j+1) z * M s =
        ∫⁻ y, weight p.D (j+1) z * (ENNReal.ofReal (shift W (d.m j s) y) *
          C (append s (observe W (d.test j) y))) ∂(P : Measure T)
      rw [lintegral_const_mul _ hk]
      exact congrArg (weight p.D (j+1) z * ·) (d.one_step W hc s)
    · apply lintegral_congr
      intro z
      have hw : weight p.D (j+1+1) z = weight p.D (j+1) z * p.D (j+1) z :=
        prod_range_succ _ _
      rw [d.fixed_succ W j,hw,mul_assoc]
      rfl

theorem change {C : State I n → ℝ≥0∞} (hc : Measurable C) :
    (∫⁻ z, C (d.displaced W n z) ∂base P v) =
      ∫⁻ z, C (d.fixed W n z) ∂((d.line W).run W hv).ν := by
  let p := (d.line W).run W hv
  have hm := (p.steps.measurable_weight le_rfl).mono (p.filtration.le _) le_rfl
  have h : Measurable (fun z => C (d.fixed W n z)) :=
    hc.comp ((d.fixed_measurable W n).mono ((history T).le _) le_rfl)
  rw [Process.ν,law,lintegral_withDensity_eq_lintegral_mul _ hm h]
  exact d.change_prefix W hv le_rfl hc

theorem change_density {C : State I n → ℝ≥0∞} (hc : Measurable C) :
    (∫⁻ z, C (d.displaced W n z) ∂base P v) =
      ∫⁻ z, ENNReal.ofReal (((d.line W).run W hv).density z.1 z.2) * C (d.fixed W n z)
        ∂(Seed.product P : Measure (ℕ → T)).prod volume := by
  let p := (d.line W).run W hv
  have hm : Measurable (fun z : Space T => ENNReal.ofReal (p.density z.1 z.2)) :=
    p.measurable.ennreal_ofReal
  have h : Measurable (fun z => C (d.fixed W n z)) :=
    hc.comp ((d.fixed_measurable W n).mono ((history T).le _) le_rfl)
  rw [d.change W hv hc,p.joint,lintegral_withDensity_eq_lintegral_mul _ hm h]
  rfl

theorem change_law :
    (base P v).map (d.displaced W n) = ((d.line W).run W hv).ν.map (d.fixed W n) := by
  have ha := (d.displaced_measurable W le_rfl).mono ((history T).le _) le_rfl
  have hb := (d.fixed_measurable W n).mono ((history T).le _) le_rfl
  ext S hS
  have hh : Measurable (S.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hS
  have h := d.change W hv hh
  rw [← lintegral_map hh ha,← lintegral_map hh hb,lintegral_indicator hS,lintegral_indicator hS,
    setLIntegral_const, setLIntegral_const,one_mul,one_mul] at h
  exact h

end Critical.ScoreNoise.Protocol
