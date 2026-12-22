import Critical.SpatialTotalStable
import Critical.SpatialFourthRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreeStableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {θ : ℝ}


open Shot Alarm.OffBall
variable {Y : ℝ} (a : s.Account Y) {b : ℕ → Input} (g : ∀ i, s.Room (b i))
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {k : ℕ} {r : ℕ → ℝ}

/-- Finitely many active cells at the limiting parameter must already be
active simultaneously along sufficiently late members of the sequence. -/
theorem thin_limit {D : ℝ} {F : ℕ → C(UnitTorus,ℝ)} {G : ℕ → ℕ → C(UnitTorus,ℝ)}
    (ht : ∀ l < k, Tendsto (fun n => G n l) atTop (𝓝 (F l)))
    (hr : ∀ n, D ≤ r n)
    (hs : ∀ n, ThinPrefix s.grid (G n) k (r n) C) : ThinPrefix s.grid F k D C := by
  intro l hl u
  let L := rowCells s.grid F D l u
  have ha (i) (hi : i ∈ L) : ∀ᶠ n in atTop, i ∈ rowCells s.grid (G n) (r n) l u := by
    obtain ⟨hd,y,hy,hu⟩ := ((s.grid.tiles l).litNear_iff _ _ _ _).mp hi
    have hv : Continuous (fun f : C(UnitTorus,ℝ) => f y) := continuous_id.eval continuous_const
    filter_upwards [((hv.tendsto _).comp (ht _ (Nat.lt_of_succ_lt hl))).eventually
      (eventually_ne_nhds hu)] with n hn
    exact ((s.grid.tiles l).litNear_iff _ _ _ _).mpr
      ⟨hd.trans_le (mul_le_mul_of_nonneg_right (hr n) (Real.sqrt_nonneg _)),y,hy,hn⟩
  obtain ⟨n,hn⟩ := ((L.eventually_all).mpr ha).exists
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (show L ⊆
    rowCells s.grid (G n) (r n) l u from fun _ hi => hn _ hi))) (hs n l hl u)

include a in
theorem thin_reach (D : ℝ) (hk : k ≤ s.grid.k) (hT : 0 ≤ T)
    (hf : ∃ᶠ u in 𝓝 w, ∃ d : s.Room u, ∃ (b : ℝ) (E : Set (ℕ → Ω)),
      1 ≤ b ∧ D ≤ b ∧ (ν₀).real E ≤ T ∧
        ∀ z ∉ E, ThinPrefix s.grid (fun i => d.frozenMask i z) k (b+2) C) :
    ∃ (b : ℝ) (E : Set (ℕ → Ω)), 1 ≤ b ∧ D ≤ b ∧
      MeasurableSet E ∧ (ν₀).real E ≤ T ∧
      ∀ z ∉ E, ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C := by
  obtain ⟨b,hb,hg⟩ := exists_seq_forall_of_frequently hf
  choose v r E hr hr' he hh using hg
  let R := max 1 D
  let G := {z | ¬ ThinPrefix s.grid (fun i => h.frozenMask i z) k (R+2) C}
  have hx : (ν₀).real G ≤ T := by
    refine bounded_limit hT ?_ he
    filter_upwards [h.sample_move (Y:=Y) v hb] with z hz h'
    by_contra hn
    obtain ⟨p,hp',hu⟩ := exists_seq_forall_of_frequently (show ∃ᶠ i in atTop, z ∉ E i
      from not_eventually.mp hn)
    refine h' (thin_limit (r:=fun j => r (p j)+2)
      (G:=fun n i => (v (p n)).frozenMask i z) ?_ ?_ (fun i => hh (p i) z (hu i)))
    · intro l hl
      exact (h.frozen_mask_limit v a (hl.trans_le hk) hz).comp hp'
    · exact fun n => add_le_add (max_le (hr _) (hr' _)) le_rfl
  refine ⟨R,toMeasurable (ν₀) G,le_max_left _ _,le_max_right _ _,
    measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact hx
  intro z hz
  exact Classical.byContradiction fun hn => hz (subset_toMeasurable (ν₀) G hn)

end Room
end Gauge
end Critical.Shield.Method.Vary
