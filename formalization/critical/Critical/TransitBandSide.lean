import Critical.TransitBandMatch
import Critical.TransitOriginal

/-! Reconstruction of the side test using only one stopped value
per mass. At the top vertex the gap is evaluated at the actual
terminal mass before passing to the first dyadic cutoff. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitBandSideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}


open Vary MeanPath Body
variable {q φ W d B s m} {k j : ℕ} {a b T : ℝ}

variable (q φ W d B s m)

def LooseSide (R : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let r := q.point (j+1) (z (j+1))
  let y := q.trackMass (q.align φ W d B s m) i x (j+1)
  q.Started φ W d B s m R r j ∧
  (q.physicalMean φ W d B s m (q.radialChoice d B s) (j+1) r.i r.G y =
    q.localMean φ W d B s m (j+1) (p (j+1)) →
    q.HeldMeans φ W d B s m r y j (p j) (z j) (scale j)) ∧
  (j+1 = i.last → ∀ (hi : Record.Corridor i.length i)
      (hx : |x| ≤ q.L*Real.exp (2*i.length)),
    q.HeldMeans φ W d B s m (q.terminalPoint i x hi hx) (q.plan i).base (j+1)
      (p (j+1)) (z (j+1)) (scale j))



theorem band_start (u U : ℝ)
    (hη : 0 < q.η) (he : ∀ᶠ j in atTop, q.EndSegments φ W d B s m J A j) :
    q.BaseGap φ W d B s m u U J A := by
  let C := 2*(2/d.s.β)^(1/4:ℝ)
  have hc : 0 < C := by unfold C; have := s.beta; positivity
  have hw := ((Cutoff.width_tendsto (u := u)).mul_const U).const_mul C
  rw [zero_mul,mul_zero] at hw
  have hh := (q.model φ (Seed.copy W 0)).diverges (u := u)
  filter_upwards [hh.eventually he,hw.eventually
    (ge_mem_nhds (div_pos (Real.sqrt_pos.mpr (half_pos s.beta)) (by norm_num : (0:ℝ) < 4))),
    Seed.sqrt_defect (u := u),terminal_corridor,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    hh.eventually (scale_tendsto.eventually (eventually_ge_atTop 1))]
    with i h₀ ht hx hi hn hs'
  intro hb a ha b x F hmass hlast
  obtain ⟨hl,hu⟩ := i.dyadic hn
  have hd := h₀ i.last le_rfl (q.terminalPoint i x hi hmass) hl hu.le b hb
    (q.short_terminal hi hmass hx) (hlast hi hmass)
  have hα : 1/4*(scale i.last)^(-q.η) ≤ 1 := by
    change 1 ≤ scale i.last at hs'
    linarith only [Real.rpow_le_one_of_one_le_of_nonpos hs' (neg_nonpos.mpr hη.le)]
  refine (hd.close_value s.beta (scale_pos _) i.length_pos hu.le hα).trans ?_
  change C * |b+i.width*a-b| ≤ _
  rw [add_sub_cancel_left,abs_mul,abs_of_pos i.width_pos]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha i.width_pos.le) hc.le).trans ht

private theorem terminal_gaps {x y a b ε t : ℝ}
    (h : |a-b| ≤ t/4) (hx : |x-a| ≤ ε) (hy : |y-b| ≤ ε) (he : ε ≤ t/8) : |y-x| ≤ t/2 := by
  rw [abs_sub_comm]
  linarith only [h,hx,hy,he,abs_sub_le x a y,abs_sub_le a b y,(abs_sub_comm b y)]

theorem band_side {u U : ℝ}
    (hσ : 0 < q.massRate) (hgap : q.BaseGap φ W d B s m u U J A)
    (hclose : ∀ᶠ j in atTop, q.Closeness φ W d B s m R j) :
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
        q.LooseSide φ W d B s m ((3/2)*R) i b l →
        q.LooseSide φ W d B s m ((3/2)*R) i x l →
        q.Side φ W d B s m ((3/2)*R) i x l := by
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (scale_tendsto.const_mul_atTop (show 0 < 8*(2*q.massRate) by positivity)))
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (hclose.and
    ((q.stored_gap φ W d B s m U).and (ht.eventually
      (ge_mem_nhds (div_pos (Real.sqrt_pos.mpr (half_pos s.beta)) (by norm_num : (0:ℝ) < 8))))))
  filter_upwards [eventually_ge_atTop j₀] with j hj
  filter_upwards [hgap,terminal_corridor] with i hi hc
  intro hb a hu b x hx hlast l hl hk hclock hp hz hshift hbase h
  have hh := h₀ l (hj.trans hl)
  refine ⟨hh.1 _ _ hclock hbase.1 h.1 ?_,h.2⟩
  rcases Nat.eq_or_lt_of_le hk with he|he
  · have hε : Real.exp (-(8*(2*q.massRate))*scale l) ≤ Real.sqrt (d.s.β/2)/8 := by
      rw [neg_mul]
      exact hh.2.2
    have hm := hi hb a hu hx hlast
    rw [← he] at hm
    have ht' := h.2.2 he hc hx
    exact terminal_gaps hm ht'.1 ht'.2 hε
  exact (h₀ (l+1) ((hj.trans hl).trans (Nat.le_succ l))).2.1 he hp hz hshift

end Critical.Trajectory.Chart
