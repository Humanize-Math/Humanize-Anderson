import Critical.ClockTimeInstrument

/-! The two measurements at a reset are compared to a single
value on the actual course. The incoming displacement vanishes
because its reference matrix has just been updated. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalCrossingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem Gauge.time_face (v : Gauge W φ m B M) (hB : 0 < B)
    (hβ : β ≤ 1/100000000) (hn : N ≤ M) (hu : M ≤ 2*N) (x : State) :
    ∃ i < (v.sample x).r.k, -N/100 ∈ (v.sample x).r.arc i := by
  have hp := v.pos
  have h₀ : (v.sample x).r.logPoint 0 ≤ -N/100 :=
    (v.log_first_le x hB).trans (by linarith only [hn,hp])
  have he : -N/100 < (v.sample x).r.logPoint (v.sample x).r.k := by
    rw [v.terminal]
    linarith only [hp,hu,mul_le_mul_of_nonneg_right hβ hp.le]
  obtain ⟨hl,hh⟩ := (v.sample x).r.first_spec h₀ he.le
  exact ⟨_,lt_of_le_of_ne hl (fun he' => by rw [he'] at hh; exact (not_le_of_gt he) hh.1),hh⟩

namespace Instrument

variable {d : ℝ} {Y : ∀ {M}, Gauge W φ m B M → State → ℕ → ℝ}
  (h : Instrument W φ m B J R N r d Y)

theorem changes (hF : h.Uses p F) (e : Tube W φ m B J R N)
    (hf : r.Follows p) (hB : 0 < B) (hβ : β ≤ 1/100000000) (hl : L ≤ 2*N) :
    p.Transitions x kept F (fieldCost r.K N r.c) (sensitivity r.K N r.δ d) := by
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
  rw [p.left,sub_self,norm_zero,mul_zero,add_zero] at hc
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hc]

include h in
theorem sampled (e : Tube W φ m B J R N)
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
    p.Sampled x kept r.K N r.δ r.c d j t (Y s x l) (Y g (p.piece x j t) k) := by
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
  rw [ht₀,p.initial,sub_self,norm_zero,mul_zero,add_zero] at h₀
  exact h₁.sampled (by unfold fieldCost; positivity) (by unfold sensitivity; positivity)
    h₂ ht h₀ (h.point hF hf hl hj ht rfl hv hc hk hk')

end Instrument
end Critical.Shield.Method.Vary
