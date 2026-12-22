import Critical.TransitResetSample
import Critical.TransitGateStage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitResetWalkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


def stateLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (S : ℝ) (x : State) : Law :=
  if h : 0 < S then (record h x).law φ (Seed.copy W 0)
  else (record zero_lt_one x).law φ (Seed.copy W 0)

/-- Damped tests on a fixed strip and a fixed mesh shift. The cutoff
of the Fourier test is the destination dyadic length Z, which can be
smaller than the strip's own stopping length N on the first strip. -/
def LawRays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N Z C α : ℝ) (r : Rules) : Prop :=
  ∀ (L : ℝ), (4/3)*N ≤ L → L ≤ 2*N →
    ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
    ∃ F : (Fourier → ℝ) → Input → ℝ, ∀ w, Site W φ m B J R N L n w →
      w ∈ r.domain N n ∧
      (∃ h : RealAxis.Anchor φ (Seed.copy W 0),
        h.law = stateLaw W φ (-w.1) w.2.1 ∧ h.sized Z C α ∧
        ∀ f, Controlled Z f → h.average f = F f w) ∧
      ∀ f, Controlled Z f → NearLip (F f) w ∧
        ∀ d ∈ (r.tests N n).good w,
          LocalRay (F f) w (direction d) (C * Real.exp (-5*α*Z))

def OnSites (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ)
    {N L : ℝ} (p : StripChain State (-L) (-N)) (x : State) : Prop :=
  ∀ j < p.n, ∀ n : ℕ, Trajectory.Slot n (p.time j) (p.time (j+1)) →
    (∀ t ∈ p.arc j, dist (kinetic (p.piece x j t)) (kinetic (p.node x j)) ≤ (1/(n:ℝ)^4)/2) →
    ∀ t ∈ p.arc j, Site W φ m B J R N L n (p.frame x j t)

namespace LawRays
variable (h : LawRays W φ m B J R N Z C α r)
include h

theorem single (hf : r.Follows p) (hlo : (4/3)*N ≤ L) (hhi : L ≤ 2*N)
    (hs : OnSites W φ m B J R p x) (hz : 1 ≤ Z) (hc : 0 ≤ C)
    (hj : j < p.n) (ht : p.time j < p.time (j+1)) :
    LawSteps φ (Seed.copy W 0) (stateLaw W φ (-p.time (j+1)) (p.node x (j+1)))
      (stateLaw W φ (-p.time j) (p.node x j)) Z C α 1 := by
  obtain ⟨n,hs',_,hw,hk⟩ := hf.2.2 _ hj
  have ha := p.order (Nat.zero_le j)
  have hb := p.order (show j+1 ≤ p.n from hj)
  rw [p.start] at ha
  rw [p.stop] at hb
  have hh : N < (n:ℝ)+1 := by linarith only [hs'.strip.1,hb,ht]
  have ha' : activeStrip N n := ⟨hh.le,by linarith only [hs'.strip.2,ha,ht,hhi,show 0 ≤ (n:ℝ) from Nat.cast_nonneg _]⟩
  obtain ⟨F,hF⟩ := h L hlo hhi n ha' hh
  have ham (t : ℝ) (hx : t ∈ p.arc j) :=
    hF _ (hs _ hj n hs' (hk x) t hx)
  let μ : ℝ → Law := fun t => stateLaw W φ (-t) (p.piece x j t)
  have hv : 0 ≤ C*Real.exp (-5*α*Z) := by positivity
  have hd : p.time (j+1)-p.time j ≤ 1 := by
    have hu : 1 ≤ (n:ℝ) := by exact_mod_cast hs'.pos
    exact hs'.length.trans (div_le_self zero_le_one (one_le_pow₀ hu))
  have hh := LawSteps.sampled (W := Seed.copy W 0) (φ := φ) (r := α)
    μ (fun f => F f ∘ p.frame x j) ht.le hz hv
    (fun t ht => (ham t ht).2.1)
    (fun f htest => p.transport x (j := j) Set.Subset.rfl
      (fun t ht => ((ham t ht).2.2 f htest).1)
      (fun t ht => (((ham t (Ico_subset_Icc_self ht)).2.2 f htest).2 _
        (hw _ (ham t (Ico_subset_Icc_self ht)).1))))
    (mul_le_of_le_one_right hv hd)
  simpa only [μ,p.left,p.right] using hh

theorem walk (hf : r.Follows p) (hlo : (4/3)*N ≤ L) (hhi : L ≤ 2*N)
    (hs : OnSites W φ m B J R p x) (hz : 1 ≤ Z) (hc : 0 ≤ C) :
    ∃ n ≤ p.n, LawSteps φ (Seed.copy W 0)
      (stateLaw W φ N (p.node x p.n)) (stateLaw W φ L x) Z C α n := by
  have hu (j : ℕ) (hj : j ≤ p.n) :
      ∃ n ≤ j, LawSteps φ (Seed.copy W 0)
        (stateLaw W φ (-p.time j) (p.node x j)) (stateLaw W φ L x) Z C α n := by
    induction j with
    | zero =>
      rw [p.start,neg_neg,p.initial]
      exact ⟨0,le_rfl,LawSteps.nil⟩
    | succ j ih =>
      obtain ⟨n,hn,hd⟩ := ih (Nat.le_of_succ_le hj)
      rcases (p.le j).eq_or_lt with he|ht
      · have he' : p.node x (j+1) = p.node x j := by rw [← p.right,← he,p.left]
        rw [← he,he']
        exact ⟨n,by omega,hd⟩
      exact ⟨1+n,by omega,(h.single hf hlo hhi hs hz hc hj ht).append hd⟩
  simpa only [p.stop,neg_neg] using hu p.n le_rfl

end LawRays
end Critical.Shield.Method.Vary
