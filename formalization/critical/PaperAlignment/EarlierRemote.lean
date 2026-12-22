import Critical.SpatialRestartUniform
import Critical.SpatialRestartOrder

/-! No fixed exponent is needed in the spatial truncation. For
each K₂, the cubic spatial separation pays for this arbitrary rate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
variable {κ γ : ℝ}

theorem remote_rate (C u K₂ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ A in atTop, ∀ {T : ℝ}, T ≤ A^12 →
      T*8*C^2 * Real.exp (u*A + -(κ*A^3/336)) ≤ Real.exp (-K₂*A) := by
  filter_upwards [remote_price C (u+K₂) hκ, eventually_ge_atTop (0:ℝ)] with A he ha
  intro T ht
  apply le_of_mul_le_mul_right _ (Real.exp_pos (K₂*A))
  rw [mul_assoc (T*8*C^2),←Real.exp_add,←Real.exp_add,
    show u*A + -(κ*A^3/336) + K₂*A = (u+K₂)*A + -(κ*A^3/336) by ring]
  exact (he ht).trans (Real.exp_le_exp.mpr (by linarith))

theorem short_rate (K₂ : ℝ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ) (hγ : 0 < γ) :
    ∀ᶠ A in atTop, ∀ {N θ : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
      d.Channels → d.NoiseAgrees k → d.EnergyRow hk (Real.exp (γ*A)) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)) ∧
        ∀ {i D : ℕ}, d.WideGuard hk i D → ∀ X x, d.ShortResponse hk X i D x E
          (Real.exp (4*γ*A)) (Real.exp (-K₂*A)) := by
  obtain ⟨κ,C,hκ,_,h⟩ := pulse_bound W φ m B
  filter_upwards [local_price q hγ,remote_rate C (historyExponent m+16) K₂ hκ,
    cube_price M,Spatial.face_small (show (0:ℝ)<1/100 by norm_num),
    eventually_ge_atTop m.dependency] with A hp he hd hs hm
  intro N θ s w d k hk hg ha hE
  obtain ⟨E,hb,hf,hE⟩ := hE
  refine ⟨E,hb,hf,?_⟩
  intro i D hi X x
  have ht := d.fit.pos hk
  let r := Tangent.Radii.radius N A θ k
  have hr : r ≤ Real.exp (-A/100) := (Real.log_le_iff_le_exp ht).mp (d.radius_upper hk)
  have hc : Spatial.Small r := hs.shrink ht (by
    rw [show -(1/100)*A = -A/100 by ring]; linarith only [hr,ht])
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  have hl := (s.scheduled d.fit d.small hk).bound
  have hA := s.pos
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hu : ∀ z, ‖(d.room.self_of_nhds).jointRate (coord (s.grid.firstFace
      (-Critical.Budget.a*A)+1)) (level s N θ k) z‖ ≤ Real.exp ((historyExponent m+16)*A) :=
    fun z => ((d.room.self_of_nhds).jointRate_bound _ hl z).trans ((hg _ hl).trans hv)
  obtain ⟨hq,hT,hx⟩ := hd d.fit
  refine d.short_response hk X hi x hn hm ha ?_ hc.unit hκ.le (h d hk hc) hq hu
    (he hT) (Real.one_le_exp_iff.mpr (by positivity)) (Real.exp_pos _).le
    (hp (by positivity) hT ((Nat.cast_le.mpr hl).trans s.grid.count)) hE
  have hh := (mul_le_mul_of_nonneg_left hr (show 0 ≤ A^3 by positivity)).trans hx
  linarith only [hh]


#print axioms short_rate

end Board
end Gauge
end Critical.Shield.Method.Vary