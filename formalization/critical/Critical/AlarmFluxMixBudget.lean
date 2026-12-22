import Critical.AlarmFluxMixPolar

/-! Price the main mixed term and the discarded moving diagonal
separately. The latter is controlled only by two scalar moments. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem shape_cost (a : RealAxis.HeatSymbol) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (ha : a.ω = matrixSymbol G) (x : ℝ) :
    volumeCost (shapeKernel a x) ≤ 4*radiusTime x := by
  have hp : 0 < 2*Mass.link a x 0 := mul_pos zero_lt_two
    (cutoffGreenSymbol_pos (Mass.pos _) (a.pos _))
  have hl : Mass.link a x 0 ≤ radiusTime x := cutoffGreenSymbol_le_time (a.pos _)
  have hg := green_cost a hG ha (Mass.pos x) (Mass.diagonal x)
  rw [diagonal_cost,mul_one] at hg
  refine (volumeCost_add_le _ _).trans ?_
  rw [volumeCost_smul,volumeCost_smul,Complex.norm_real,Real.norm_of_nonneg hp.le,
    diagonal_cost,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [hg,hl]

theorem sub_price (u v : UnitTorusL2) :
    volumeCost (u-v) ≤ volumeCost u + volumeCost v := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ v]
  refine (volumeCost_add_le _ _).trans_eq ?_
  rw [volumeCost_smul,norm_neg,norm_one,one_mul]

theorem price_smul {y : ℝ} (hy : 0 ≤ y) (u : UnitTorusL2) :
    volumeCost (y • u) = y*volumeCost u := by
  rw [← Complex.coe_smul,volumeCost_smul,Complex.norm_real,Real.norm_of_nonneg hy]

variable {r : v.Retained} {H T : ℝ}

def componentAt (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x s : ℝ) :=
  covariant (supply P) (twist ((full v).field j x) (J (full v) j x) x s) x

theorem mixed_polar (r : v.Retained) (ho : v.p.Origin W φ L B)
    (hj : j ≤ r.k) (hx : x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1))) :
    mixedAt v x j x = (radiusTime x/2) • (componentAt v j x 1 - componentAt v j x (-1)) -
      ((r.profile j x * meanJ (full v) j x:ℝ):ℂ) • shapeKernel v.p.a x := by
  obtain ⟨p,u⟩ := sym_fields (full v) ho (hj.trans r.prior) hx
  rw [mixed_self r hj,mixedError,crossResidual,cross_polar _ p u]
  rfl

theorem seed_price (r : v.Retained) (ho : v.p.Origin W φ L B)
    (hx : x = (full v).logRadius 0)
    (hF : volumeCost (componentAt v 0 x 1 - componentAt v 0 x (-1)) ≤ H)
    (hb : |r.profile 0 x| ≤ T) :
    volumeCost (mixedAt v x 0 x) ≤ radiusTime x * (H/2 + 4*T*(2/(10*q.setup.δ))^2) := by
  have hs : x ∈ Icc ((full v).logRadius 0) ((full v).logRadius 1) := by
    rw [hx]
    exact left_mem_Icc.mpr ((full v).ordered _ (Nat.zero_le _))
  obtain ⟨G,hG,_,ha⟩ := ho.reference 0
  have hp := Mass.pos x
  have ht := (abs_nonneg _).trans hb
  have hj := constant_bound (full v) ho (Nat.zero_le _) hs
  rw [mixed_polar r ho (Nat.zero_le _) hs]
  refine (sub_price _ _).trans ?_
  rw [price_smul (half_pos hp).le,volumeCost_smul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hF (half_pos hp).le)
    (mul_le_mul (mul_le_mul hb hj (abs_nonneg _) ht)
      (shape_cost v.p.a hG (by rw [ha]; rfl) x) (volumeCost_pos _) (by positivity))).trans_eq (by ring)

local notation "τ" => Scan.Track.logRadius (full v)

theorem jump_price (r : v.Retained) (ho : v.p.Origin W φ L B) (hj : j < r.k)
    (hx : x = τ (j+1))
    (hF : ∀ s : ℝ, |s| ≤ 1 →
      volumeCost (componentAt v (j+1) x s - componentAt v j x s) ≤ H)
    (hb : |r.profile j x| ≤ 1) {D : ℝ}
    (he : |r.profile (j+1) x - r.profile j x| ≤ T)
    (hm : |meanJ (full v) (j+1) x - meanJ (full v) j x| ≤ D) :
    mixedChange v j ≤ H + 4*(T*(2/(10*q.setup.δ))^2+D) := by
  subst x
  let x := τ (j+1)
  have hp := Mass.pos x
  have hs : j < v.j := hj.trans_le r.prior
  obtain ⟨G,hG,_,ha⟩ := ho.reference 0
  let c := (2/(10*q.setup.δ))^2
  have hu : |r.profile (j+1) x * meanJ (full v) (j+1) x -
      r.profile j x * meanJ (full v) j x| ≤ T*c + D := by
    have hh := constant_bound (full v) ho hs ((full v).outgoing hs)
    have ht := (abs_nonneg _).trans he
    rw [show r.profile (j+1) x * meanJ (full v) (j+1) x -
        r.profile j x * meanJ (full v) j x =
        (r.profile (j+1) x-r.profile j x)*meanJ (full v) (j+1) x +
        r.profile j x*(meanJ (full v) (j+1) x - meanJ (full v) j x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul he hh (abs_nonneg _) ht)
      ((mul_le_mul hb hm (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [mixedChange,Mass.jumpCost]
  refine (div_le_iff₀ hp).mpr ?_
  rw [mixed_polar r ho hj ((full v).outgoing hs),mixed_polar r ho hj.le ((full v).incoming hs),
    sub_sub_sub_comm,← smul_sub,sub_sub_sub_comm,← sub_smul,← Complex.ofReal_sub]
  refine (sub_price _ _).trans ?_
  rw [price_smul (half_pos hp).le,volumeCost_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    ((sub_price _ _).trans (add_le_add (hF 1 (by norm_num)) (hF (-1) (by norm_num)))) (half_pos hp).le)
    (mul_le_mul hu (shape_cost v.p.a hG (by rw [ha]; rfl) x) (volumeCost_pos _)
      ((abs_nonneg _).trans hu))).trans_eq (by unfold c x; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark

