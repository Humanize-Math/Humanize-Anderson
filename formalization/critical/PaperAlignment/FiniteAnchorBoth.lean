import PaperAlignment.ReferencePower
import PaperAlignment.FiniteCapped
import Critical.Clock
import PaperAlignment.FiniteAnchorProfile

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchorBothFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open TwoLoop.Physical TwoLoop.Return

variable {tail : TailRange}

open Reset LinearFlow LinearFlow.Meter Reset.Comparison


def SameFaces (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop :=
  ∀ {M : ℝ} (v : Gauge W φ m B M) {x : State},
    N ≤ M → M ≤ 2*N → Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*M) R →
    ∀ i < (v.sample x).r.k, ∀ j < (v.sample x).r.k,
      -N/100 ∈ (v.sample x).r.arc i → -N/100 ∈ (v.sample x).r.arc j →
      |couplingClock (v.observedClock x j (-N/100)) -
        couplingClock (v.observedClock x i (-N/100))| ≤ 1/N

theorem anchor_same_faces (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m)
    (hg : ∀ r : Rules, ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r) :
    ∀ᶠ N in atTop, SameFaces W φ m B J R N := by
  obtain ⟨X,hX⟩ := anchor_profile h hb hβ d
  obtain ⟨c,Y,hc,hY⟩ := face_agreement h hb hβ d
  let r := physicalRule W φ m B J R (le_max_left 1280 (max X Y)) zero_lt_one hc
  have hk : max X Y ≤ r.K := le_max_right _ _
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) r.c r.rate).const_mul r.K
  rw [mul_zero] at ht
  filter_upwards [hX (r:=r) ((le_max_left _ _).trans hk),
    hY (a:=r) ((le_max_right _ _).trans hk) le_rfl,hg r,
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 8)),eventually_gt_atTop (0:ℝ)]
    with N hp hf hg' he hn
  intro M v x hm hu hx ht i hi j hj hi' hj'
  have hu' (k) (hk : k < (v.sample x).r.k) (ha : -N/100 ∈ (v.sample x).r.arc k) :
      1 ≤ v.observedClock x k (-N/100) := by
    obtain ⟨hQ,hl,hv⟩ := hp hg' v hm hu hx ht k hk ha
    have hh := lt_of_lt_of_le (by positivity : 0 < 1/(4*N)) hl
    change 1 ≤ Real.sqrt (v.observedMatrix x k (-N/100)).det / (d₀*v.observedVar x k (-N/100))
    rw [le_div_iff₀ (mul_pos d₀_range.1 hh)]
    linarith only [abs_le.mp (det_control (by norm_num) (by norm_num) hQ),
      mul_le_mul_of_nonneg_right d₀_range.2 hh.le,hv]
  refine (TwoLoop.clock_lipschitz (hu' j hj hj') (hu' i hi hi')).trans
    ((hf hg' v hm le_rfl hu hx ht i hi j hj hi' hj').1.trans ?_)
  rw [fieldCost,le_div_iff₀ hn]
  rw [Real.rpow_one] at he
  linarith only [he]

end Gauge
end Critical.Shield.Method.Vary
