import Critical.NodeSite
import Critical.NodeObservable

/-! Part II, §19. The local spectral averaging argument applies to
every fixed real unit vector. Neither translations nor orthogonality are
needed to pass the insertions. -/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace
local instance singleWaveVectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

structure RealVector where
  vec : UnitTorusL2
  unit : ‖vec‖ = 1
  real : unitTorusL2Conjugation vec = vec

def waveObs {c : ℝ} {Ω : Type*} (f₀ : RealVector)
    (s : Schedule c) (i : ℕ) (A : Ω → Hamiltonian) (j k : ℕ) (ω : Ω) : ℝ :=
  entry f₀.vec (nodes (s.data i) (s.scalar i) A j k ω)

end Critical.Readout

namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveNodeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000
variable (f₀ : RealVector)
variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed
variable {Z : Type} [MeasurableSpace Z] {p a : ℕ} {φ : UnitTorusMollifier}
  {ε M D δ n w r R₀ h g : ℝ} {z : UnitTorus} {E : Set UnitTorus}
  {hε : 0 < ε} {G : KineticMatrix}
  (l : CutLayer Z p) (x : Cells.Mask p) (i : Fin p) (v ω : Z)
  {c : ℝ} (s : Schedule c) (m j k : ℕ)

def waveSigned :=
  waveObs f₀ s m ((l.sample (Function.update x i true)).A) (j+1) (k+1) v -
  waveObs f₀ s m ((l.sample (Function.update x i false)).A) (j+1) (k+1) v

theorem waveUnit (b : Sample Z) (hs : Small s m) :
    |waveObs f₀ s m b.A (j+1) (k+1) ω| ≤ 1 := by
  apply (entry_le f₀.unit _).trans
  exact (actual_inverse b ω s m j (k+1) (Nat.succ_pos k)).2.trans
    (inv_le_one_of_one_le₀ (damping_large s m (k+1) hs (Nat.succ_pos k)))

theorem waveCrude (hs : Small s m) : |waveSigned f₀ l x i v s m j k| ≤ 2 := by
  refine (abs_sub _ _).trans ?_
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (waveUnit f₀ v s m j k _ hs) (waveUnit f₀ v s m j k _ hs)

theorem waveTest (d : Response φ hε z r w) (u : ℝ) (y : Z)
    (hy : ∀ b : Bool, let f := l.sample (Function.update x i b)
      Response.Line φ hε z r w f v f y g u) :
    Test (forced l x i v false) (forced l x i v true) ω d.P g (w^2) (damping s m (k+1))
      u (addend s m (j+1)) f₀.vec |waveSigned f₀ l x i y s m j k| := by
  have H (b : Bool) := shifted d (forced l x i v b) ω (l.sample (Function.update x i b))
    y g u s m j (k+1) (Nat.succ_pos k) (hy b)
  refine ⟨_,_,H false,H true,?_⟩
  rw [waveSigned,waveObs,waveObs,entry_diff]
  exact Complex.abs_re_le_norm _



theorem measured_wave (b : Sample Z) :
    Measurable (waveObs f₀ s m b.A (j+1) (k+1)) := by
  let e := f₀.vec
  have he : Continuous (fun x : Operator => (⟪e,x e⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner (continuous_id.clm_apply continuous_const))
  exact he.measurable.comp (measured b s m j (k+1) (Nat.succ_pos k))

variable {u : Rates s.budget} {b : Activation u}
  (a₀ : ActiveRadius s.β (scale m)) {Q : ℝ}

def waveWeight (E : Set UnitTorus) :=
  ExtraLift.localSq E f₀.vec (field s m j) (resolvent s m j k (l.sample x) ω) (a₀.w/s.d m)

open LocalAverage in
theorem waveSite (d : Response φ hε z r w) (hc : Large M D δ n) (hD : 0 ≤ D)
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
    (hj : ∀ u ∈ Set.Ioc (0:ℝ) h, ∃ t : Z, J (y+u) = |waveSigned f₀ l x i t s m j k| ∧
      ∀ b : Bool, let f := l.sample (Function.update x i b)
      Response.Line φ hε z r w f v f t g u) :
    Nonempty (ExtraLift.Collar J y h (waveWeight f₀ l x ω s m j k a₀ E)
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
    (show Forward (base (l.sample x) ω (damping s m (k+1))) (addend s m (j+1))
      (nodes (s.data m) (s.scalar m) (l.sample x).A (j+1) (k+1) ω) f₀.vec (s.d m)
      from ⟨(actual_inverse (l.sample x) ω s m j (k+1) (Nat.succ_pos k)).1,
        real_addend s m (j+1),f₀.real,s.hd m⟩) hr hh'
    (exponent s m (j+1) (k+1) (Nat.succ_pos k)) J y _ ?_ ?_
  · intro u hu'
    obtain ⟨t,ht',h⟩ := hj u hu'
    rw [ht']
    exact waveTest f₀ l x i v ω s m j k d u t h
  · rw [estimateAt,hh]
    exact absorb a₀ (field s m j) h₂ hd hD rfl hp

end Critical.Collar.Node
