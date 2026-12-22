import Critical.AlarmFluxMixScalar
import Critical.AlarmFluxMixThird

/-! The two crossed cubic terms are evaluated on the genuine tape.
The ordinary trajectory supplies all the lower-order errors apart
from the constant velocity of the mark. -/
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

def cubicAt (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x : ℝ) :=
  mixedCubic (supply P) ((full v).field j x) (J (full v) j x) v.p.a x

theorem velocity_sym (r : Scan.Track v) (ho : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    SymField (r.velocity j x) ∧ SymField (velocity r j x) := by
  obtain ⟨C,hC,hc⟩ := r.bounded ho hj
  obtain ⟨D,hD,hd⟩ := Mark.bounded r ho hj
  refine ⟨⟨r.measurable_velocity ho.regular hj hx _,⟨C,hC,fun z => (hc x hx z).2⟩,?_⟩,
    ⟨velocity_meas r ho hj hx _,⟨D,hD,fun z => (hd x hx z).2⟩,
      (velocity_control r ho hj hx).symm⟩⟩
  intro z u w
  simp only [Scan.Track.velocity,ContinuousLinearMap.mul_apply,r.field_symm ho hj hx z,connector_symm]

theorem cubic_eq (r : v.Retained) (ho : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1))) :
    mixedSource v x j x =
      cubicAt v j x + (meanJ (full v) j x:ℂ) • principal v.p.a x
        (diagonalError (supply P) (r.field j x) x (r.profile j x)) -
      ((scalarDrift v j x * meanJ (full v) j x + r.profile j x * driftJ (full v) j x:ℝ):ℂ) •
        shapeKernel v.p.a x := by
  obtain ⟨h,g⟩ := sym_fields (full v) ho (hj.trans r.prior) hx
  obtain ⟨d,f⟩ := velocity_sym (full v) ho (hj.trans r.prior) hx
  unfold Visit.Retained.profile
  rw [earlier_field r hj]
  exact mixed_split (supply P) v.p.a x h g d f

def cubicBudget (A M e H d : ℝ) := e + 8*M*H + 4*((64+8*A)*H*M + A*d)

private theorem cubic_ineq {A M e H d u m g l b B n s t : ℝ}
    (hA : 0 ≤ A) (hn : 0 < n) (ht : 0 < t) (hs : 0 ≤ s)
    (hu : u ≤ t*(e/n + e*s)) (hm : |m| ≤ M)
    (hg : 0 ≤ g) (hg' : g ≤ H/n + H*s)
    (hl : |l| ≤ (64+8*A)*H/n) (hb : |b| ≤ A/n) (hd : |B| ≤ d) :
    u + |m| * (8*t*g) + (|l| * |m| + |b| * |B|)*(4*t) ≤
      t*(cubicBudget A M e H d / n + cubicBudget A M e H d * s) := by
  have hM := (abs_nonneg _).trans hm
  have hd' := (abs_nonneg _).trans hd
  have hH := (abs_nonneg _).trans hl
  have hc : 0 ≤ (64+8*A)*H := by
    simpa only [zero_mul] using (le_div_iff₀ hn).mp hH
  refine (add_le_add (add_le_add hu (mul_le_mul hm
    (mul_le_mul_of_nonneg_left hg' (by positivity)) (by positivity) hM))
    (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul hl hm (abs_nonneg _) hH)
      (mul_le_mul hb hd (abs_nonneg _) (by positivity))) (by positivity))).trans ?_
  unfold cubicBudget
  simp only [div_eq_mul_inv]
  linarith only [mul_nonneg (mul_nonneg ht.le hs) (add_nonneg
    (mul_nonneg hc hM) (mul_nonneg hA hd'))]

theorem cubic_cost (r : v.Retained) (ho : v.p.Origin W φ L B)
    (hn : 1 ≤ v.p.i.length)
    (ht : ∀ x, radiusTime x ≤ v.cut → (radiusTime x/4)^2 * scalarTrace (radiusTime x/4) ≤ 1)
    {H d e : ℝ} (h : r.Anchored H) (hj : j < r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (hb : r.profile j x ≤ 1200/β/v.p.i.length)
    (hd : |driftJ (full v) j x| ≤ d)
    (he : volumeCost (cubicAt v j x) ≤
      radiusTime x * (e/v.p.i.length + e*Real.exp (-(x-r.logRadius 0)))) :
    let k := cubicBudget (1200/β) ((2/(10*q.setup.δ))^2) e H d
    volumeCost (mixedSource v x j x) ≤
      radiusTime x * (k/v.p.i.length + k*Real.exp (-(x-r.logRadius 0))) := by
  have hx' := hx
  rw [tick_same r hj.le,tick_same r hj] at hx'
  obtain ⟨G,hG,_,ha⟩ := ho.reference j
  have hb' : |r.profile j x| ≤ 1200/β/v.p.i.length := by
    rw [abs_of_nonneg (show 0 ≤ r.profile j x from variance_nonneg _ _)]
    exact hb
  rw [cubic_eq r ho hj.le hx']
  exact (price_source (a := v.p.a) hG (by rw [ha]; rfl) x _ _ _ _ _ _).trans
    (cubic_ineq (div_nonneg (by norm_num) q.beta.le) v.p.i.length_pos (Mass.pos x)
      (Real.exp_pos _).le he (constant_bound (full v) ho (hj.le.trans r.prior) hx')
      (volumeCost_pos _) (h.cov j hj.le x hx) (scalarDrift_bound r ho hn ht h hj.le hx hb) hb' hd)

end Critical.Shield.Alarm.OffBall.Source.Mark
