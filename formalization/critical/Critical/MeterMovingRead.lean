import Critical.StripInteriorRate
import Critical.MeterScreenDiff

/-! Follow a measurement using the current physical matrix,
with the sampling schedule of the active strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalMovingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Trajectory (Ray)
open Trajectory.Chart (moveCost)
open Trajectory.Chart.Partition (movingRate)
variable {d : ℝ}

structure MovingRead (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    (d : ℝ) (Y : ∀ {M}, Gauge W φ m B M → State → ℕ → ℝ) where
  read : ∀ {A}, Gauge W φ m B A → Input → ℝ
  active : ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
    ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → Site W φ m B J R N L n w →
    ContinuousAt (read g) w ∧
    (A < -w.1 → -w.1 < (n:ℝ)+1 → w ∈ r.domain N n ∧ NearLip (read g) w ∧
      ∀ a ∈ (r.tests N n).good w, ‖kinetic a‖ ≤ moveCost r.K N r.δ →
        Ray (read g) w (direction a) (movingRate r.K N r.δ r.c d))
  compare : ∀ {L A M : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M)
    {x z : State}, N ≤ A → A ≤ M → M ≤ L → L ≤ 2*N → M ≤ (⌊A⌋₊:ℝ)+1 →
    Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
    ∀ i < (v.sample x).r.k, -N/100 ∈ (v.sample x).r.arc i →
      |Y v x i - read g (-M,x,z)| ≤ fieldCost r.K N r.c/4

variable {Y : ∀ {M}, Gauge W φ m B M → State → ℕ → ℝ}

namespace MovingRead
variable (h : MovingRead W φ m B J R N r d Y)

def Uses (p : StripChain State (-L) (-N)) (F : ℕ → Input → ℝ) :=
  ∀ j < p.n, ∃ g : Gauge W φ m B (-p.time (j+1)), F j = h.read g

theorem choose (e : Tube W φ m B J R N) (p : StripChain State (-L) (-N)) :
    ∃ F, h.Uses p F := by
  classical
  refine ⟨fun j => if hj : j < p.n then h.read (e.gauges _ (at_stop hj)).some else 0,?_⟩
  intro j hj
  exact ⟨_,dif_pos hj⟩


theorem steady (hF : h.Uses p F) (e : Tube W φ m B J R N)
    (hf : r.Follows p) (hb : 2*β ≤ 1) (hl : L ≤ 2*N) (hx : CheckAt s x J R (-β*L) i) :
    p.InteriorRate x kept F (movingRate r.K N r.δ r.c d) := by
  intro j hj ht' t ht hu
  obtain ⟨n,hs,_,hw,hk⟩ := hf.2.2 _ hj
  obtain ⟨g,hg⟩ := hF _ hj
  have hh := Site.of_kept e hb hl hx hj ht hu hs (hk _ _ ht)
  obtain ⟨hc,ha⟩ := h.active g (slot_index hs ht') (at_stop hj) (neg_le_neg ht.2) hh
  rw [hg]
  refine ⟨hc,?_⟩
  intro ht₀
  obtain ⟨h₁,h₂,h₃⟩ := ha (neg_lt_neg ht₀.2)
    (show -t < (n:ℝ)+1 by linarith only [hs.strip.1,ht₀.1])
  exact ⟨h₂,h₃ _ (hw _ h₁) ((hf.2.1 x).speed j hj t ht)⟩

theorem point (hF : h.Uses p F) (hf : r.Follows p) (hl : L ≤ 2*N)
    (hj : j < p.n) (ht : t ∈ p.arc j)
    (hm : M = -t) (hv : Trajectory.Body.Safe β J M (p.piece x j t))
    (hc : Through (v.sample (p.piece x j t)) P (-β*L) R)
    {l : ℕ} (hi : l < (v.sample (p.piece x j t)).r.k)
    (hi' : -N/100 ∈ (v.sample (p.piece x j t)).r.arc l) :
    |Y v (p.piece x j t) l - p.seen x F j t| ≤ fieldCost r.K N r.c/4 := by
  subst M
  obtain ⟨n,hs,_,_,_⟩ := hf.2.2 _ hj
  obtain ⟨g,hg⟩ := hF _ hj
  have h₀ : n ≤ ⌊-p.time (j+1)⌋₊ :=
    Nat.le_floor (by linarith only [hs.strip.2])
  have h₁ : (n:ℝ) ≤ ⌊-p.time (j+1)⌋₊ := by exact_mod_cast h₀
  have he := h.compare g v (z:=p.node x j) (at_stop hj) (neg_le_neg ht.2)
    (StripChain.sizes hj ht).2 hl (by linarith only [h₁,hs.strip.1,ht.1]) hv hc l hi hi'
  rw [neg_neg] at he
  rw [StripChain.seen,hg]
  exact he

end MovingRead
end Critical.Shield.Method.Vary
