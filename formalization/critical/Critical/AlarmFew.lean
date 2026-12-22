import Critical.AlarmRegion

/-! A single exceptional family controls the total number of nonzero
masks in every polynomially large window, simultaneously at all
earlier levels. The exponent in the size of the window may be fixed
after the uniform cell bound has been chosen. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter
open scoped ENNReal FixedMass Topology
open Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {v : Visit (law P : Measure (Space Ω)) scope}

def Visit.dense (v : Visit (law P : Measure (Space Ω)) scope)
    (hv : Regular v.p) (d : ℕ) (D : ℝ) :=
  {z | ∃ j < v.j, D < ((v.lit W hv d j z).card:ℝ)}

private theorem poly (K : ℝ) (d k : ℕ) :
    ∀ᶠ L : ℝ in atTop, |K| * L*((3^4*L^(4*d))^k) ≤ Real.exp (L/2) := by
  let c : ℝ := |K| * (3^4)^k
  let p : ℕ := 1+4*d*k
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑p)
    (1/2) (by norm_num)).const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with L hL
  rw [Real.rpow_natCast,show -(1/2)*L = -(L/2) by ring,Real.exp_neg,← mul_assoc,← div_eq_mul_inv] at hL
  refine le_trans (le_of_eq ?_) ((div_lt_one (Real.exp_pos _)).mp hL).le
  unfold c p
  rw [pow_add,pow_one,pow_mul L (4*d),mul_pow]
  ring

theorem few (hp : m.Profiles) (hl : Tendsto (length b) atTop atTop)
    (hr : ∀ n, (b n).p.Origin W φ L B) (hs : ∀ n, (b n).Trusted) (M : ℝ) :
    ∃ (D : ℝ) (_ : 0 ≤ D) (f : Faults b M),
    ∀ d n, f.bad d n = (b n).dense W (hr n).regular d D := by
  have hL := (hr 0).start.hl
  have hB := (hr 0).start.hb
  have hn : Tendsto (fun n => (b n).p.N) atTop atTop :=
    tendsto_atTop_mono (fun n => (show length b n/2 ≤ (b n).p.N by
      change (b n).p.i.length/2 ≤ _
      linarith only [(hr n).high])) (hl.atTop_div_const (by norm_num : (0:ℝ) < 2))
  obtain ⟨A,hA,h⟩ := region_price W φ m hp hL hB
  obtain ⟨k,hk⟩ := exists_nat_gt ((rate M + 1)/(β/2))
  have hb : 0 < β := q.setup.beta
  have he : rate M < β/2*k - 1/2 := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < β/2)).mp hk]
  let D := (k:ℝ)*(2*(A+1)+1)^4
  refine ⟨D,by unfold D; positivity,⟨fun d n => (b n).dense W (hr n).regular d D,?_⟩,
    fun _ _ => rfl⟩
  intro d
  refine ⟨β/2*k-1/2,he,?_⟩
  filter_upwards [hn.eventually h,hl.eventually (poly q.setup.loss.K d k)] with n hc hx
  let v := b n
  let z := hr n
  let μ : Measure (Space Ω) := law P
  let F (j : Fin v.j) := {w | D < ((v.lit W z.regular d j w).card:ℝ)}
  have heq : v.dense W z.regular d D = ⋃ j, F j := by
    ext w
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩,fun ⟨j,h⟩ => ⟨j,j.isLt,h⟩⟩
  have hlow : 0 ≤ v.p.N := by linarith only [z.high,v.p.i.length_pos]
  have hj : (v.j:ℝ) ≤ |q.setup.loss.K| * length b n :=
    ((Nat.cast_le.mpr v.inside.le).trans v.p.r.count).trans
      (mul_le_mul (le_abs_self _) z.start.low hlow (abs_nonneg _))
  rw [← ofReal_measureReal (μ := μ) (s := v.dense W z.regular d D)
    (measure_ne_top μ _),heq]
  apply ENNReal.ofReal_le_ofReal
  let C := (3^4*length b n^(4*d))^k
  let E := Real.exp (-(β/2*k)*length b n)
  have hc' (j : Fin v.j) : μ.real (F j) ≤ C*E := hc v rfl z (hs n) j j.isLt d k
  refine (measureReal_iUnion_fintype_le F).trans ((Finset.sum_le_sum
    (fun j _ => hc' j)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  have ht : 0 ≤ C := by have := v.p.i.length_pos; change 0 ≤ (3^4*v.p.i.length^(4*d))^k; positivity
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hj ht).trans hx)
    (show 0 ≤ E from (Real.exp_pos _).le)).trans_eq ?_
  unfold E
  rw [← Real.exp_add]
  congr 1
  ring

end Critical.Shield.Alarm

