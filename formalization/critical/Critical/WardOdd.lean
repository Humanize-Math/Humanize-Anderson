import Critical.WardTransfer

/-! Vanishing of odd mixed moments. The number of positions
decreases by two at each application of the recurrence. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance WardOddFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance WardOddProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward

theorem odd_slots {J : Type} [Fintype J] [DecidableEq J] (f : J → I) (s : Finset J)
    (hs : s.card % 2 = 1) : (∫ x, ∏ l ∈ s, ξ φ W i (f l) x ∂μ) = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have he (x : Ω) := Finset.mul_prod_erase s (fun l => ξ φ W i (f l) x) hj
    simp_rw [← he]
    rw [mode_integral]
    apply Finset.sum_eq_zero
    intro l hl
    have hh := Finset.erase_ssubset hj
    have hu := Finset.erase_ssubset hl
    have hp := Finset.card_pos.mpr ⟨l,hl⟩
    rw [Finset.card_erase_of_mem hj] at hp
    have ho : ((s.erase j).erase l).card % 2 = 1 := by
      rw [Finset.card_erase_of_mem hl,Finset.card_erase_of_mem hj]
      omega
    rw [ih _ (hu.trans hh) ho,mul_zero]

theorem odd_modes {n : ℕ} (hn : n % 2 = 1) (f : Fin n → I) :
    (∫ x, ∏ l, ξ φ W i (f l) x ∂μ) = 0 := odd_slots φ W i f Finset.univ (by simpa using hn)

theorem integrable_modes {n : ℕ} (f : Fin n → I) :
    Integrable (fun x => ∏ l, ξ φ W i (f l) x) μ :=
  (mode_identity W φ i 0 f).plain _

theorem odd_one : (∫ x, ξ φ W i k x ∂μ) = 0 := by
  simpa [Fin.prod_univ_succ] using odd_modes φ W i (n := 1) (by decide) ![k]

theorem odd_three (j l : I) :
    (∫ x, ξ φ W i k x * ξ φ W i j x * ξ φ W i l x ∂μ) = 0 := by
  simpa [Fin.prod_univ_succ,mul_assoc] using odd_modes φ W i (n := 3) (by decide) ![k,j,l]

theorem odd_five (j l n r : I) :
    (∫ x, ξ φ W i k x * ξ φ W i j x * ξ φ W i l x * ξ φ W i n x * ξ φ W i r x ∂μ) = 0 := by
  simpa [Fin.prod_univ_succ,mul_assoc] using odd_modes φ W i (n := 5) (by decide) ![k,j,l,n,r]

end Critical.Trajectory.FirstContact.Outer
