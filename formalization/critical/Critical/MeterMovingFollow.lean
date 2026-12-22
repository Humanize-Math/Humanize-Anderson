import Critical.MeterMovingRead

/-! Compare both endpoints and use the actual measurement at
each switch before summing the errors along the chain. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace MovingRead


variable {d : ℝ} {Y : ∀ {M}, Gauge W φ m B M → State → ℕ → ℝ}
  (h : MovingRead W φ m B J R N r d Y)

theorem changes (hF : h.Uses p F) (e : Tube W φ m B J R N)
    (hf : r.Follows p) (hB : 0 < B) (hβ : β ≤ 1/100000000) (hl : L ≤ 2*N) :
    ∀ j, j+1 < p.n → kept j (p.time (j+1)) → kept (j+1) (p.time (j+1)) →
      |p.seen x F (j+1) (p.time (j+1)) - p.seen x F j (p.time (j+1))| ≤ fieldCost r.K N r.c/2 := by
  intro j hj hu _
  have hj' := Nat.lt_of_succ_lt hj
  have ht : p.time (j+1) ∈ p.arc j := right_mem_Icc.mpr (p.le j)
  have ht' : p.time (j+1) ∈ p.arc (j+1) := left_mem_Icc.mpr (p.le (j+1))
  obtain ⟨v,i,hv⟩ := e.at_kept (by linarith only [hβ]) hl hj' ht hu
  obtain ⟨hn,hL⟩ := StripChain.sizes hj' ht
  obtain ⟨l,hi,hi'⟩ := v.time_face hB hβ hn (hL.trans hl) (p.piece x j (p.time (j+1)))
  have ha := h.point hF hf hl hj' ht rfl hv.valid hv.cap hi hi'
  rw [p.right] at hv hi hi' ha
  have hb : CheckAt v (p.piece x (j+1) (p.time (j+1))) J R (-β*L) i := by rwa [p.left]
  have hc := h.point hF hf hl hj ht' rfl hb.valid hb.cap (l:=l)
    (by rwa [p.left]) (by rwa [p.left])
  rw [p.left] at hc
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hc]

include h in
theorem charged (e : Tube W φ m B J R N)
    (hf : r.Follows p) (hB : 0 < B) (hβ : β ≤ 1/100000000) (hl : L ≤ 2*N)
    (hx : CheckAt s x J R (-β*L) i) (hd : 0 < d)
    (hj : j < p.n) (ht : t ∈ p.arc j)
    (g : Gauge W φ m B (-t))
    (hv : Trajectory.Body.Safe β J (-t) (p.piece x j t))
    (hc : Through (g.sample (p.piece x j t)) P (-β*L) R)
    {l k : ℕ} (hi : l < (s.sample x).r.k)
    (hi' : -N/100 ∈ (s.sample x).r.arc l)
    (hk : k < (g.sample (p.piece x j t)).r.k)
    (hk' : -N/100 ∈ (g.sample (p.piece x j t)).r.arc k) :
    p.Charged x kept r.K N r.δ r.c d j t (Y s x l) (Y g (p.piece x j t) k) := by
  obtain ⟨F,hF⟩ := h.choose e p
  have h₁ := h.steady hF e hf (by linarith only [hβ]) hl hx
  have h₂ := h.changes (x:=x) hF e hf hB hβ hl
  have hK : 0 < r.K := by linarith only [r.size]
  have hN := (e.gauges N le_rfl).some.pos
  have ht₀ := (p.left x 0).trans (p.initial x)
  have he : L = -p.time 0 := by rw [p.start,neg_neg]
  have hs : CheckAt s (p.piece x 0 (p.time 0)) J R (-β*L) i := by rwa [ht₀]
  have h₀ := h.point hF hf hl hf.1 (left_mem_Icc.mpr (p.le 0)) he hs.valid hs.cap (l:=l)
    (by rwa [ht₀]) (by rwa [ht₀])
  rw [ht₀] at h₀
  exact StripChain.moving_charged (F:=F) (by unfold fieldCost; positivity) (by unfold sensitivity; positivity)
    (fun _ hi _ he => h₁.bound hi he) h₂ h₀ (h.point hF hf hl hj ht rfl hv hc hk hk')

end MovingRead
end Critical.Shield.Method.Vary
