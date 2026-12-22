import Critical.TransitEndMatch
import Critical.TransitOriginal

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitEndSideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}


private theorem gap_of_segments (u U : ℝ)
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
  let r := q.terminalPoint i x hi hmass
  have hd := h₀ i.last le_rfl r hl hu.le b hb
    (q.short_terminal hi hmass hx) (hlast hi hmass)
  change 1 ≤ scale i.last at hs'
  have hh' : 1/4*(scale i.last)^(-q.η) ≤ 1 := by
    have hu' := Real.rpow_le_one_of_one_le_of_nonpos hs' (neg_nonpos.mpr hη.le)
    linarith only [hu']
  refine (hd.close_value s.beta (scale_pos _) i.length_pos hu.le hh').trans ?_
  change C * |b+i.width*a-b| ≤ _
  rw [add_sub_cancel_left,abs_mul,abs_of_pos i.width_pos]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha i.width_pos.le) hc.le).trans ht

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem side_lines
    (data : Tilt.Data W φ m q.L B J A rates e (|m.badRate|+12)) (hL : 2 ≤ q.L) (hj : 1 ≤ J)
    (hr : 0 < R) (hJ : Half.threshold φ q.L B R < J-1) (ha : 4*R < A)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B)
    (hB : 0 < B) (norms : Collar.normalized m) (hη : 0 < q.η) (hη' : q.η < 1/512)
    (hσ : 0 < q.massRate) (u U : ℝ) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    |(q.plan i).base| ≤ q.L*Real.exp (2*i.length) → q.FirstStart φ W d B s m R i →
    ∀ a : ℝ, |a| ≤ U →
      let b := (q.plan i).base
      let x := b+i.width*a
      |x| ≤ q.L*Real.exp (2*i.length) →
      ∀ l, j ≤ l → l < i.last →
        q.ShortClock (q.point (l+1) (q.record i x (l+1))) →
        q.ExactAt φ W d B s m (l+1) (q.record i b (l+1)) →
        q.ExactAt φ W d B s m (l+1) (q.record i x (l+1)) →
        |q.measuredShift i a (l+1)| ≤ 2*U+1 →
        q.Side φ W d B s m R i x l → q.ReturnLines φ W d B s m i x l 7 := by
  have h₀ := q.end_segments φ W d B s m hB norms hs data hη hη'
  have hgap := q.gap_of_segments φ W d B s m u U hη h₀
  have hside := q.side_chord φ W d B s m data hL hj hr hJ ha hs hσ hgap
  have hlast := q.started_last φ W d B s m data hL hj hr hJ ha hs u U
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (h₀.and
    (scale_tendsto.eventually (eventually_ge_atTop 1)))
  filter_upwards [hside,eventually_ge_atTop j₀] with j h₁ h₂
  filter_upwards [h₁,hlast,Seed.sqrt_defect (u := u),terminal_corridor] with i h₃ h₄ h₅ hi
  intro hb hstart a hu b x hx l hl hk hclock hp hz hshift h
  have hs' := h₄ hb hstart a hu
  obtain ⟨hf,he,ht⟩ := h₃ hb a hu hx hs' l hl hk hclock hp hz hshift h
  obtain ⟨hseg,hN⟩ := hj₀ l (h₂.trans hl)
  obtain ⟨ha',he',hh⟩ := hseg.pair hN hη _ _ hclock hf
  refine ⟨⟨ha',he he'⟩,hh,?_⟩
  intro hl'
  have hd := dyadic_of_lt hk
  rw [← hl'] at hd
  have hh' := hs' hi hx
  rw [← hl'] at hh'
  have hu' := hseg (l+1) (Nat.le_succ l) _ hd.1 hd.2.le b hb (q.short_terminal hi hx h₅) hh'
  exact ⟨broaden hu' (mul_pos s.beta (scale_pos _)) i.length_pos (scale_pos l),ht hl' hi hx⟩

end Critical.Trajectory.Chart

