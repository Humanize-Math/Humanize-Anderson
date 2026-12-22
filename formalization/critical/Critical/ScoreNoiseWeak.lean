import Critical.ScoreNoiseIntegral

/-!
# A continuous representative along the anchor

For a fixed fresh noise and a Hilbert-space mean curve, the raw
pairing and the continuous primitive agree almost everywhere in time.
We keep the prescribed value at zero as the integration constant.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Set
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000

structure Weak (f g : ℝ → ℝ) : Prop where
  localInt : ∀ a b, IntervalIntegrable g volume a b
  delta : ∀ᵐ t : ℝ, f t = f 0 + ∫ s in (0:ℝ)..t, g s

def primitive (c : ℝ) (g : ℝ → ℝ) (t : ℝ) := c + ∫ s in (0:ℝ)..t, g s

theorem primitive_curve (c : ℝ) {g : ℝ → ℝ} (hi : ∀ a b, IntervalIntegrable g volume a b) :
    IntegralCurve (primitive c g) g := by
  refine ⟨hi,fun a b => ?_⟩
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]
  ring

namespace Weak
variable {f g f' g' : ℝ → ℝ}

theorem of_curve (q : IntegralCurve f g) : Weak f g :=
  ⟨q.localInt,.of_forall fun t => by rw [← q.delta]; ring⟩

theorem version (q : Weak f g) : f =ᵐ[volume] primitive (f 0) g := q.delta

theorem add (q : Weak f g) (r : Weak f' g') :
    Weak (fun t => f t + f' t) (fun t => g t + g' t) := by
  refine ⟨fun a b => (q.localInt a b).add (r.localInt a b),?_⟩
  filter_upwards [q.delta,r.delta] with t ht ht'
  rw [intervalIntegral.integral_add (q.localInt 0 t) (r.localInt 0 t),ht,ht']
  ring

theorem sub (q : Weak f g) (r : Weak f' g') :
    Weak (fun t => f t - f' t) (fun t => g t - g' t) := by
  refine ⟨fun a b => (q.localInt a b).sub (r.localInt a b),?_⟩
  filter_upwards [q.delta,r.delta] with t ht ht'
  rw [intervalIntegral.integral_sub (q.localInt 0 t) (r.localInt 0 t),ht,ht']
  ring

theorem sum {n : ℕ} {F G : ℕ → ℝ → ℝ} (q : ∀ j < n, Weak (F j) (G j)) :
    Weak (fun t => ∑ j ∈ Finset.range n, F j t) (fun t => ∑ j ∈ Finset.range n, G j t) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨fun a b => intervalIntegrable_const,by simp⟩
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih (fun j hj => q j (Nat.lt_succ_of_lt hj))).add (q n (Nat.lt_succ_self _))

end Weak

variable {Ω T E : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace E]
  {ρ : Measure Ω} {P : Measure T}

theorem primitive_measurable {g : Ω × ℝ → ℝ} (hg : Measurable g) {c : Ω → ℝ}
    (hc : Measurable c) :
    Measurable (fun z : Ω × ℝ => primitive (c z.1) (fun s => g (z.1,s)) z.2) := by
  let F (z : (Ω × ℝ) × ℝ) := g (z.1.1,z.2)
  have hm : Measurable F := hg.comp (measurable_fst.fst.prodMk measurable_snd)
  let U := {z : (Ω × ℝ) × ℝ | 0 < z.2 ∧ z.2 ≤ z.1.2}
  let V := {z : (Ω × ℝ) × ℝ | z.1.2 < z.2 ∧ z.2 ≤ 0}
  have hu : MeasurableSet U := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.snd)
  have hv : MeasurableSet V := (measurableSet_lt measurable_fst.snd measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have he (z : Ω × ℝ) : primitive (c z.1) (fun s => g (z.1,s)) z.2 =
      c z.1 + ((∫ s, U.indicator F (z,s)) - ∫ s, V.indicator F (z,s)) := by
    rw [primitive,intervalIntegral,← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [he]
  exact (hc.comp measurable_fst).add
    ((hm.indicator hu).stronglyMeasurable.integral_prod_right'.measurable.sub
      (hm.indicator hv).stronglyMeasurable.integral_prod_right'.measurable)

variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
  [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
  {r : Ω → E} {Z : Ω → T} {h m : E × ℝ → RealTorusL2} {R : ℝ}

theorem weak_pair (hr : Measurable r) (hz : Measurable Z)
    (hl : ρ.map Z = P) (hind : IndepFun r Z ρ)
    (hm : Measurable m) (hh : Measurable h) (hb : ∀ x t, ‖h (x,t)‖ ≤ R)
    (hq : ∀ x, IntegralCurve (fun t => m (x,t)) (fun t => h (x,t))) :
    ∀ᵐ x ∂ρ, Weak (fun t => pair W (m (r x,t)) (Z x))
      (fun t => pair W (h (r x,t)) (Z x)) := by
  let F (z : (E × T) × ℝ) := pair W (m (z.1.1,z.2)) z.1.2
  let G (z : (E × T) × ℝ) := pair W (h (z.1.1,z.2)) z.1.2
  let H (z : (E × T) × ℝ) := primitive (F (z.1,0)) (fun s => G (z.1,s)) z.2
  have mf : Measurable F := (pair_measurable W).comp
    ((hm.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  have mg : Measurable G := (pair_measurable W).comp
    ((hh.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  have mh : Measurable H := primitive_measurable mg
    (mf.comp (measurable_id.prodMk measurable_const))
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hr.aemeasurable hz.aemeasurable).mp hind
  rw [hl] at hmap
  refine ae_of_ae_map (p := fun y : E × T =>
    Weak (fun t => F (y,t)) (fun t => G (y,t))) (hr.prodMk hz).aemeasurable ?_
  rw [hmap]
  have h₁ (n : ℕ) : ∀ᵐ y ∂(ρ.map r).prod P,
      Integrable (fun s => G (y,s)) (volume.restrict (Ioc (-(n:ℝ)) n)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_integrable
      (f := fun y s => G (y,s)) mg.stronglyMeasurable)).mpr
    refine .of_forall fun x => ?_
    exact (pair_integrable_prod W (volume.restrict (Ioc (-(n:ℝ)) n))
      (h := fun s => h (x,s)) (hh.comp (measurable_const.prodMk measurable_id))
      (hb x)).prod_left_ae
  have h₂ : ∀ᵐ y ∂(ρ.map r).prod P, ∀ᵐ t : ℝ, F (y,t) = H (y,t) := by
    apply (Measure.ae_ae_comm (p := fun y t => F (y,t) = H (y,t))
      (measurableSet_eq_fun mf mh)).mpr
    refine .of_forall fun t => ?_
    have mt : Measurable (fun y : E × T => (y,t)) := measurable_id.prodMk measurable_const
    apply (Measure.ae_prod_iff_ae_ae (p := fun y => F (y,t) = H (y,t))
      (measurableSet_eq_fun (mf.comp mt) (mh.comp mt))).mpr
    refine .of_forall fun x => ?_
    exact pair_interval W (h := fun s => h (x,s)) (hh.comp
      (measurable_const.prodMk measurable_id)) (hb x) (hq x) t
  filter_upwards [ae_all_iff.mpr h₁,h₂] with y hy hy'
  refine ⟨fun a b => ?_,hy'⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max |a| |b|)
  have ha := abs_lt.mp ((le_max_left _ _).trans_lt hn)
  have hb' := abs_lt.mp ((le_max_right _ _).trans_lt hn)
  have hI : IntegrableOn (fun s => G (y,s)) (Ioc (-(n:ℝ)) n) := hy n
  exact ⟨hI.mono_set (Ioc_subset_Ioc ha.1.le hb'.2.le),
    hI.mono_set (Ioc_subset_Ioc hb'.1.le ha.2.le)⟩

end Critical.ScoreNoise
