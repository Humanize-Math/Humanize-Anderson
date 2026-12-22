import Critical.TransitGateWindow
import Critical.StripSound
import Critical.SpatialKernelFinal
import Critical.PathFixedPrefix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateActualInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



theorem gate_gauges (m : Method q.setup) (hd : β ≤ 10*q.δ)
    (hs : Trajectory.Chart.SeedRange φ (Seed.copy W 0) β 2 B) :
    ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N) := by
  obtain ⟨T,ht⟩ := hs q
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (256:ℝ),
    fits q.setup m.width.B] with N hN hn hf
  have hp : 0 < N := by linarith only [hn]
  have hw := hf _ (record_length hp 0).ge
  rw [record_length] at hw
  have ha (x : State) := (ht N hN (record hp x).i (record_length hp x).ge
    (by rw [record_length]; linarith only [hp]) (record hp x).size.strength).1
  exact ⟨⟨hp,hn,hd,ha,hw,(ha 0).grid_exists.some⟩⟩

private theorem half_budget (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 < (β/2/6)^(1/4:ℝ)*K ∧ 8*(10*(2*β))*K < 1/100 := by
  let z := (β/2/6)^(1/4:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have he : z ^ 4 = β/2/6 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ β/2/6)]
    norm_num
  have hu : z ≤ 1/100 := by
    apply (pow_le_pow_iff_left₀ hz.le (by norm_num : (0:ℝ) ≤ 1/100)
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [he]
    linarith
  refine ⟨2/z,(le_div_iff₀ hz).mpr (by linarith),?_,?_⟩
  · change 1 < z * (2/z)
    rw [mul_div_cancel₀ _ hz.ne']
    norm_num
  · rw [← mul_div_assoc,div_lt_iff₀ hz]
    have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hu 3) hz.le
    rw [← pow_succ,he] at hl
    linarith

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Availability at half the original logarithmic rate uses the
same covering and the same smallness of the kinetic correction. -/
theorem gate_windows_twice (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hd : β ≤ 10*q.δ) (hδ : q.δ ≤ 2*β) (hu : β ≤ 1/100000000)
    (hT : TalentiSharpSobolev4) (hc : OffBall.Clipping W φ 64 B)
    (hs : Trajectory.Chart.SeedRange φ (Seed.copy W 0) (β/2) 2 B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m B J R N := by
  obtain ⟨K,hK,hm,hk⟩ := half_budget q.beta hu
  have hk' : 8*(10*q.half.setup.δ)*K < 1/100 := by
    have hh : q.half.setup.δ ≤ 2*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  have hg := gate_gauges m.half (show β/2 ≤ 10*q.half.δ by
    change β/2 ≤ 10*q.δ
    linarith only [hd,q.beta]) hs
  obtain ⟨l,hl⟩ := (uniform_closed W φ m.half 2 (by norm_num) d.half hb hT).exists
  filter_upwards [eventually_gt_atTop (100*(radialPrice m.half P (rateAt l)+1)),
    eventually_ge_atTop (80:ℝ)] with R hR hr
  have hp : 0 < R := by linarith only [hr]
  have hb' : 40 ≤ R := by linarith only [hr]
  filter_upwards [large_height φ (rateAt l) q.half.beta (2*R)] with J hJ
  have ha : 6*R ≤ (rateAt l).height φ (β/2) J := by linarith only [hJ,hp]
  obtain ⟨e,h,hmean⟩ := hl J
  have hi := inward (by norm_num) hb d.half hh hK hk' hT h (hmean K hm)
  have hg' := Spatial.incoming_from_peel h hb d.half hc hT hh hK hk' hm hp ha hg (by
    filter_upwards [hi] with M hi
    intro g x hx
    exact (hi _ (g.at_length x) (g.valid hx) R hR hb' ha).reliable)
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (hg.and (hi.and ((h 1 zero_lt_one).and
    ((Gauge.clock_bound W φ q.half m.half).and
      (Gauge.scalm W φ q.half m.half d.half.moving (rateAt l) hp)))))
  filter_upwards [eventually_ge_atTop N₀,hg',eventually_gt_atTop (0:ℝ),gate_charge q.beta]
    with N hn hn' hpos hprice
  refine ⟨by linarith only [hu],hr,hpos,fun _ hM => (h₀ _ (hn.trans hM)).1,
    hn',?_,?_,hprice,?_⟩
  · intro M hM z hx v
    exact ⟨_,(h₀ _ (hn.trans hM)).2.1 _ (v.at_length z) (v.valid hx) R hR hb' ha⟩
  · intro M hM z hx v
    exact (h₀ _ (hn.trans hM)).2.2.2.1 v hx
  intro M hM z hx v j ht hj
  obtain ⟨_,hi,hp',_,hh'⟩ := h₀ _ (hn.trans hM)
  have hI := hi _ (v.at_length z) (v.valid hx) R hR hb' ha
  have hn := ht.near hp ha hj
  exact hh' v hx hj ((hp' _ (v.at_length z) (v.valid hx) j hj.bound _ hj.inside hn
    (hI.reliable.2 j hj.bound hn.1)).1)

theorem gate_windows (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hd : β ≤ 10*q.δ) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hT : TalentiSharpSobolev4) (hc : OffBall.Clipping W φ 64 B)
    (hs : Trajectory.Chart.SeedRange φ (Seed.copy W 0) (β/2) 2 B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m B J R N :=
  gate_windows_twice d hh hb hd (by linarith only [hδ,q.beta]) hu hT hc hs

end Critical.Shield.Method.Vary

