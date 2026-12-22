import Critical.ClockTimeDirection

/-! A projected kinetic observation on the actual course, including sections
which need not coincide with any retained end of a visit. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan
open TwoLoop.Physical.Character TwoLoop.Physical TwoLoop.Return.Difference

theorem wave_direction :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.Origin W φ L B → MovingProbes m → j < a.r.k → priorSafe a P j →
      t ∈ a.r.arc j → t ≤ 0 →
      ∀ i l, |diff (Projection.mode (supply P) (courseField a j t)) i l| ≤
        C * value a P j t := by
  obtain ⟨C,hC,hc⟩ := direction_test
  obtain ⟨A,hA,ha⟩ := Force.Mean.initial_transport
  refine ⟨C*A,by positivity,?_⟩
  intro a j t ho hm hj hp ht h₀ i l
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  let r := full b
  have hx := full_arc (b := b) le_rfl ht
  have heq : courseField a j t = r.field j t := track_field r ho le_rfl hx
  obtain ⟨_,hb⟩ := ho.born
  obtain ⟨hl,hu⟩ := r.interval hx
  obtain ⟨T,hm',he,hh⟩ := hb.smooth_tape hm hj hl hu (r.experiment ho le_rfl hx)
  have hs := Force.tape_stationary W φ a.i m a.r j T hm' he hh
  have hi := r.mean_regular (j:=j) ho hm le_rfl hx
  have hv := r.mean_valid (j:=j) ho hm le_rfl hx
  have hlim := Force.Mean.PairPath.input_limited hi.input 1
  have heven (k : Grid 4) :
      Projection.mode (supply P) (r.field j t) (-k) =
      Projection.mode (supply P) (r.field j t) k := by
    apply integral_congr_ae
    filter_upwards with z
    change (⟪torusOperatorMode 1 (-k),r.field j t z (torusOperatorMode 1 (-k))⟫_ℂ).re =
      (⟪torusOperatorMode 1 k,r.field j t z (torusOperatorMode 1 k)⟫_ℂ).re
    rw [← unitTorusL2Conjugation_mode,← hi.real z,inner_unitTorusL2Conjugation,Complex.conj_re]
  have hd := hc hlim (hs 0) hi.input.symm i l
  rw [value,heq]
  simp only [TwoLoop.Physical.diff,heven,add_self_div_two,abs_div,
    abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  rw [mul_assoc]
  exact (div_le_self (abs_nonneg _) unit_range.1).trans
    (hd.trans (mul_le_mul_of_nonneg_left (ha h₀ hv) hC))

theorem wave_flatness (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ j < a.r.k, ∀ t ∈ a.r.arc j, t ≤ 0 →
      nearCap a P (rates.height φ β J * (coupling a.i.strength a.i.ε)^2)
        (coupling a.i.strength a.i.ε) j t → priorSafe a P j →
      ∀ i l, |diff (Projection.mode (supply P) (courseField a j t)) i l| ≤ 1/256 := by
  have he : (WickPrefix.truncated e).z ≤ 1 := min_le_right _ _
  obtain ⟨K,D,hK,_,hs⟩ := MeanPath.smooth W φ m L B J d.profiles d.moving he
  obtain ⟨C,hC,hc⟩ := wave_direction (W:=W) (φ:=φ) (m:=m) (L:=L+1) (B:=B)
  have hsmall : Tendsto (fun N => C * tiny N ^ 249) atTop (𝓝 0) := by
    simpa using (tiny_zero.pow 249).const_mul C
  filter_upwards [hs,h.mean K hK,hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/256))]
    with N hs hn hsmall
  intro a ha hr j hj t ht h₀ hcap hp i l
  have hh (k) (hk : k ≤ j) (y) (hy : y ∈ a.r.arc k) (hyt : y ≤ t) :
      MeanBound a P k y (coupling a.i.strength a.i.ε) ∧
        PeelPoints a P k y (WickPrefix.truncated e).f (WickPrefix.truncated e).z K
          (WickPrefix.truncated e).c := by
    obtain ⟨hm,hz⟩ := hn a ha hr k (hk.trans hj.le) y hy (earlier hcap hk hy hyt)
      (fun z hz => hp z (hz.trans_le hk))
    exact ⟨hm,fun z hz' => hz z ⟨hz'.1,hz'.2.trans (min_le_left _ _)⟩⟩
  have hu : MeanUpTo a P j t K (WickPrefix.truncated e) :=
    ⟨fun k hk y hy => hh k hk.le y hy
      (hy.2.trans ((a.r.logPoint_mono hk).trans ht.1)),hh j le_rfl⟩
  have hb := (hs a ha hr j hj t ht hp hu).1
  rw [ha] at hb
  exact (hc hr.origin d.moving hj hp ht h₀ i l).trans
    ((mul_le_mul_of_nonneg_left hb hC).trans hsmall.le)

end Critical.Shield.Method.MeanPath
