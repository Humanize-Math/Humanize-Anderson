import Critical.SpatialChecked

/-! The union over all mesh faces costs at most one factor linear
in the length. The resulting chain controls every pair of cells. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

variable {k : ℕ} {J : ℝ}

def Batch (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (k : ℕ)
    (w κ K : ℝ) :=
  ∃ (Y : ℕ → Contact (Space Ω) β) (E : Set (Space Ω)), MeasurableSet E ∧
    (Method.supply P).real E ≤ ((a.r.k:ℝ)+1)*Real.exp (-8*a.i.length) ∧
    ∀ z ∉ E, Chain a z k w κ K Y

theorem batch (h : Ladder a.r k w) (hb : a.τ ≤ w^2) (hw : Real.exp (-a.N) ≤ w)
    (hk : 0 < κ) (hK : 0 ≤ K) (hn : 20 ≤ a.N)
    (hd : insCost q * Real.exp (-(κ*a.N^3))*Real.exp (2*a.N) ≤ a.N^(-2:ℝ))
    (h₀ : ∀ {j : ℕ} {t : ℝ}, Face a t j → Checked a P κ K t j) :
    Batch a P k w κ K := by
  classical
  let r := radius a.r k w
  have hh (i : ℕ) (hi : k+i ≤ a.r.k) :
      ∃ (y : Contact (Space Ω) β) (E : Set (Space Ω)), MeasurableSet E ∧
      (Method.supply P).real E ≤ Real.exp (-8*a.i.length) ∧
      Frozen a (k+i) (r i) y ∧ Small (r i) ∧ (∀ z, y.WeightedGreen (r i) κ z) ∧
      ∀ z ∉ E, CellTest a.a (y.G z) a.τ (r i) (1/8) K := by
    have hu := h₀ (j := k+i) (t := Real.log (r i)) ⟨hi,h.arc hi⟩
    rwa [Checked,Real.exp_log (show 0 < r i from h.pos _)] at hu
  haveI : Nonempty (Contact (Space Ω) β) := ⟨(hh 0 h.level.le).choose⟩
  choose! Y E hE he hy hs hg ht using hh
  let I := Finset.range (a.r.k-k+1)
  have hi {i : ℕ} : i ∈ I ↔ k+i ≤ a.r.k := by
    have := h.level
    unfold I
    rw [Finset.mem_range]
    omega
  refine ⟨Y,⋃ i ∈ I, E i,MeasurableSet.biUnion I.countable_toSet (fun i ih => hE i (hi.mp ih)),
    ?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i ih => he i (hi.mp ih))).trans ?_)
    unfold I
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr (Nat.sub_le _ _)) le_rfl)
      (Real.exp_pos _).le
  · intro z hz
    refine ⟨h,hb,hw,hn,hd,hk,hK,hy,hs,?_,fun i h => hg i h z⟩
    intro i ih
    exact ht i ih z fun he => hz (Set.mem_iUnion₂_of_mem (hi.mpr ih) he)

theorem CellControl.batches (h : CellControl W₀ φ m L B J A (1/8)) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ᶠ M : ℝ in atTop,
      ∀ {a : Course (Space Ω) m}, a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a →
      Covered a P A → ∀ {k : ℕ} {w : ℝ}, Ladder a.r k w →
      a.τ ≤ w^2 → Real.exp (-a.N) ≤ w → Batch a P k w κ K := by
  obtain ⟨κ,K,hk,hK,hc⟩ := h.checked
  obtain ⟨U,hu⟩ := eventually_atTop.1 (discard hk q)
  refine ⟨κ,K,hk,hK,?_⟩
  filter_upwards [hc,eventually_ge_atTop (2*U)] with M hm hM
  intro a he ha hcov k w hl hb hw
  have hh : U ≤ a.N := by linarith only [(record_schedule ha).1.right,he,hM]
  exact batch hl hb hw hk hK (hu _ hh).1 (hu _ hh).2 (hm he ha hcov)

end Critical.Shield.Spatial
