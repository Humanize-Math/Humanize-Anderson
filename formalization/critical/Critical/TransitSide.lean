import Critical.TransitBaseGap
import Critical.TransitStarted

/-! The mean gap used to solve the alignment equation is automatic.
On complete interior vertices it is a rescaled measured shift. At the
last dyadic vertex the comparison starts at the physical cutoff. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitSideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


variable {R H : ℝ} {e : TailRange} {rates : FirstContact.Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

def Side (R : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let r := q.point (j+1) (z (j+1))
  let y := q.trackMass (q.align φ W d B s m) i x (j+1)
  q.OneStart φ W d B s m R j (p (j+1)) (z (j+1)) ∧
  (q.physicalMean φ W d B s m (q.radialChoice d B s) (j+1) r.i r.G y =
    q.localMean φ W d B s m (j+1) (p (j+1)) →
    q.HeldMeans φ W d B s m r y j (p j) (z j) (scale j)) ∧
  (j+1 = i.last → ∀ (hi : Record.Corridor i.length i)
      (hx : |x| ≤ q.L*Real.exp (2*i.length)),
    q.HeldMeans φ W d B s m (q.terminalPoint i x hi hx) (q.plan i).base (j+1)
      (p (j+1)) (z (j+1)) (scale j))

private theorem three_gaps {x y a b ε t : ℝ}
    (h : |a-b| ≤ t/4) (hx : |x-a| ≤ ε) (hy : |y-b| ≤ ε) (he : ε ≤ t/8) : |y-x| ≤ t/2 := by
  rw [abs_sub_comm]
  linarith only [h,hx,hy,he,abs_sub_le x a y,abs_sub_le a b y,(abs_sub_comm b y)]

theorem side_chord
    (data : Tilt.Data W φ m q.L B J A rates e H) (hL : 2 ≤ q.L) (hj : 1 ≤ J)
    (hr : 0 < R) (hJ : Half.threshold φ q.L B R < J-1) (ha : 4*R < A)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B) {u U : ℝ}
    (hσ : 0 < q.massRate) (hgap : q.BaseGap φ W d B s m u U J A) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    |(q.plan i).base| ≤ q.L*Real.exp (2*i.length) →
    ∀ a : ℝ, |a| ≤ U →
      let b := (q.plan i).base
      let x := b+i.width*a
      |x| ≤ q.L*Real.exp (2*i.length) → q.LastSegment φ W d B s m J A i x →
      ∀ l, j ≤ l → l < i.last →
        q.ShortClock (q.point (l+1) (q.record i x (l+1))) →
        q.ExactAt φ W d B s m (l+1) (q.record i b (l+1)) →
        q.ExactAt φ W d B s m (l+1) (q.record i x (l+1)) →
        |q.measuredShift i a (l+1)| ≤ 2*U+1 →
        q.Side φ W d B s m R i x l → q.Chord φ W d B s m J A i x l := by
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (scale_tendsto.const_mul_atTop (show 0 < 8*(2*q.massRate) by positivity)))
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((q.started_fit φ W d B s m data hL hj hr hJ ha hs).and
      ((q.stored_gap φ W d B s m U).and (ht.eventually
        (ge_mem_nhds (div_pos (Real.sqrt_pos.mpr (half_pos s.beta)) (by norm_num : (0:ℝ) < 8))))))
  filter_upwards [eventually_ge_atTop j₀] with j hj₀
  filter_upwards [hgap,terminal_corridor] with i hi hc
  intro hb a hu b x hx hlast l hl hk hclock hp hz hshift h
  have hh := h₀ l (hj₀.trans hl)
  refine ⟨hh.1 _ _ hclock h.1 ?_,h.2⟩
  rcases Nat.eq_or_lt_of_le hk with he|he
  · have hε : Real.exp (-(8*(2*q.massRate))*scale l) ≤ Real.sqrt (d.s.β/2)/8 := by
      rw [neg_mul]
      exact hh.2.2
    have hm := hi hb a hu hx hlast
    rw [← he] at hm
    have ht' := h.2.2 he hc hx
    exact three_gaps hm ht'.1 ht'.2 hε
  exact (h₀ (l+1) ((hj₀.trans hl).trans (Nat.le_succ l))).2.1 he hp hz hshift

end Critical.Trajectory.Chart
