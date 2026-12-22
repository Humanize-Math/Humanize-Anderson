import Critical.NodeEntry
import Critical.NodePatch
import Critical.NodePower

/-! Payment of a positive member of each of the two grids. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed
variable {Z : Type} [MeasurableSpace Z] {p a : ℕ} {φ : UnitTorusMollifier}
  {ε M D δ n w r R₀ h g : ℝ} {z : UnitTorus} {E : Set UnitTorus}
  {hε : 0 < ε} {G : KineticMatrix}
  (l : CutLayer Z p) (x : Cells.Mask p) (i : Fin p) (v ω : Z)
  {c : ℝ} (s : Schedule c) (m j k : ℕ)

variable {u : Rates s.budget} {b : Activation u}
  (a₀ : ActiveRadius s.β (scale m)) {Q : ℝ}

def weight (E : Set UnitTorus) :=
  ExtraLift.localSq E (s.data m).e (field s m j) (resolvent s m j k (l.sample x) ω) (a₀.w/s.d m)

theorem site (d : Response φ hε z r w) (hc : Large M D δ n) (hD : 0 ≤ D)
    (hd : 0 < δ) (h₁ : Ranges M n w r R₀ z E) (h₂ : Rate 8 n δ h g)
    (hG : matrixCube G (1/8))
    (hv : ∀ b : Bool, Ready hG (l.sample (Function.update x i b)) v w D δ)
    (hw : Ready hG (l.sample x) ω w D δ) (hs : speed w ((l.sample x).A ω))
    (he : ExteriorAt l x i v ω z R₀)
    (hr : Reflects ((l.sample x).A ω))
    (ht : Small s m) (hk : k ∈ Finset.range s.n) (hu : w^2 ≤ (s.d m)^2)
    (hh : w^2 = a₀.w^2/2)
    (hp : multiplier D δ*n^58 ≤ (overlap Q (scale m))⁻¹*(scale m)^b.p)
    (J : ℝ → ℝ) (y : ℝ)
    (hj : ∀ u ∈ Set.Ioc (0:ℝ) h, ∃ t : Z, J (y+u) = |signed l x i t s m j k| ∧
      ∀ b : Bool, let f := l.sample (Function.update x i b)
      Response.Line φ hε z r w f v f t g u) :
    Nonempty (ExtraLift.Collar J y h (weight l x ω s m j k a₀ E)
      (siteFactor b m a₀ (field s m j) (overlap Q (scale m))⁻¹)) := by
  have hw' := (Real.exp_pos _).trans_le h₁.lower
  have hp' := (mul_pos (zero_lt_one.trans_le h₂.large) hw').trans_le h₁.center
  have hh' : (s.d m)^2*(a₀.w/s.d m)^2 = 2*w^2 := by
    have hd := s.hd m
    rw [hh]
    field_simp
  refine patch (forced l x i v false) (forced l x i v true) (l.sample x) ω hc hd hD h₁ h₂ hG
    (held _ v ω (hv false)) (held _ v ω (hv true)) hw hs
    (same_outside v ω l x _ (he false)) (same_outside v ω l x _ (he true))
    (damping_large s m (k+1) ht (Nat.succ_pos k))
    (damping_small s m (k+1) ht (Finset.mem_range.mp hk) hu)
    (d.plateau hp' h₁.small h₁.inner) d.self (response_real d)
    (forward (l.sample x) ω s m j (k+1) (Nat.succ_pos k)) hr hh'
    (exponent s m (j+1) (k+1) (Nat.succ_pos k)) J y _ ?_ ?_
  · intro u hu'
    obtain ⟨t,ht',h⟩ := hj u hu'
    rw [ht']
    exact sample_test l x i v ω s m j k d u t h
  · rw [estimateAt,hh]
    exact absorb a₀ (field s m j) h₂ hd hD rfl hp

end Critical.Collar.Node
