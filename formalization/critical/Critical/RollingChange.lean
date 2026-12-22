import Critical.RollingMeters

/-! No change in the mean is charged for changing the anchor.
The incoming comparison is used only when the integer mesh index
changes. Both incoming and outgoing endpoints may have zero time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x

theorem Tube.at_kept (e : Tube W φ m B J R N) (hb : 2*β ≤ 1) (hl : L ≤ 2*N)
    (hj : j < p.n) (ht : t ∈ p.arc j) (hu : kept j t) :
    ∃ (v : Gauge W φ m B (-t)) (i : ℕ), CheckAt v (p.piece x j t) J R (-β*L) i := by
  obtain ⟨hn,hm⟩ := StripChain.sizes hj ht
  obtain ⟨v,hv⟩ := hu.2.2
  exact ⟨v,e.measure hn hu.2 hv hb hm hl⟩

theorem Meters.change (h : Meters W φ m B p F) (e : Tube W φ m B J R N)
    (hf : r.Follows p) (hc : CrossingAt W φ m B J R N L r)
    (hb : 2*β ≤ 1) (hl : L ≤ 2*N)
    (hj : j+1 < p.n) (hu : kept j (p.time (j+1))) :
    |p.seen x F (j+1) (p.time (j+1))-p.seen x F j (p.time (j+1))| ≤ cost r N := by
  have hj' : j < p.n := Nat.lt_of_succ_lt hj
  have ht := right_mem_Icc.mpr (p.le j)
  obtain ⟨v,i,hv⟩ := e.at_kept hb hl hj' ht hu
  rw [p.right] at hv
  obtain ⟨g,hg⟩ := h j hj'
  obtain ⟨w,hw⟩ := h _ hj
  have hh := e.arc (x := x) hf (le_refl (-β*L)) hj
  have h₀ := hc.price v w (at_stop hj) (neg_le_neg (p.le (j+1)))
    (StripChain.sizes hj' ht).2 (hh.upper (left_mem_Icc.mpr (p.le _))) hv
  have he := v.agree g hv.face hv.valid le_rfl rfl
  rw [StripChain.seen,StripChain.seen,hg,hw,p.at_start,p.at_end,abs_sub_comm]
  rw [he] at h₀
  exact h₀

end Critical.Shield.Method.Vary
