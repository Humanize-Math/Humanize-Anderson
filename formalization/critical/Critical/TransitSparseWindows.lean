import Critical.TransitSparseTrim
import Critical.SpatialRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseWindowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
open Spatial RealAxis.HeatSymbol
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}  {i j : ℕ} {u r t : ℝ}


theorem indexed_short (h : s.Room w) : Real.exp (-3*A) ≤ h.indexed.τ := by
  let L : ℝ := 2+1
  have hs := s.start 0
  have hb := hs.hb
  have hd : 0 < 8*(L+B+1) := by unfold L; positivity
  have hh : 8*(L+B+1) ≤ Real.exp (A-2) := by
    unfold L
    linarith only [hs.bottom,Real.add_one_le_exp (A-2)]
  change Real.exp (-3*A) ≤ micro L B (record s.pos 0).i
  rw [micro,record_length,le_div_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [Nat.floor_le s.pos.le]

end Gauge.Room
namespace Gauge
open Spatial Shot.Sparse Alarm.OffBall
variable [StandardBorelSpace Ω] {R : ℝ}

/-- The shift by one dyadic scale avoids calling on estimates at an
unobserved terminal face of the shorter mesh. -/
theorem padded_of_scarcity (hp : DelayedScarcity W φ m B J R)
    (hu : β ≤ 1) (hh : ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (h : s.Room w) (_p : s.Shot y), Spatial.Small (2*Real.exp y) →
      Spatial.Channel h.indexed W (s.grid.firstFace y) (Real.exp y) A h.cube) :
    Padded W φ m B J R := by
  obtain ⟨γ,hγ,hr⟩ := hp
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hγ
  obtain ⟨c,ξ,hc,_,he⟩ := pulse_envelope (W₀:=W) (ℕ → Ω) q hu o
  obtain ⟨p⟩ := Spatial.threshold o q ξ
  obtain ⟨H,hH⟩ := hr _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ ho p.positive p.unit p.large
  refine ⟨c,hc,?_⟩
  filter_upwards [hH,he p H,pulse_small W φ m B] with A ha hb hs s w y u h hw hf hx ht
  have he := hh h u (hs u h)
  have hh := face_times (a:=h.indexed) (j:=s.grid.firstFace y) (t:=y) ⟨u.bound,u.arc⟩
  have hi := (div_le_self (s.grid.pos (s.grid.firstFace y)).le
    (one_le_pow₀ (n:=2) he.plan.one)).trans hh.1
  have hz := hb he h.indexed_length h.indexed_short hi (ha h u hw hf hx ht)
  exact recovered u h (Real.exp_le_one_iff.mp
    ((he.small.shrink he.pos (by linarith only [he.pos])).unit)) hz

end Gauge
end Critical.Shield.Method.Vary
