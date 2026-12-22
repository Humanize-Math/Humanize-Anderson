import Critical.CollarPrepared

/-! Constants independent of the dimension of the random tape.
Evaluation on the one-point space preserves even the selected
spectral basis because both resolvents are identical. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed LocalAverage
variable {Z : Type} [MeasurableSpace Z] (l : Sample Z) (v : Z)
  {w D δ : ℝ} {G : KineticMatrix} {hG : matrixCube G (1/8)}

def pin : Sample Unit where
  ref := l.ref
  V _ := l.V v
  meas _ := measurable_const
  symm _ := l.symm v

theorem pinned (h : Ready hG l v w D δ) : Ready hG (pin l v) () w D δ :=
  ⟨h.kinetic,h.bounded,h.gap⟩

theorem weights {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Sample X) (q : Sample Y) (v : X) (u : Y)
    (hh : p.A v = q.A u) (hv : p.V v = q.V u)
    (E : Set UnitTorus) (A δ : ℝ) {t : ℝ} (ht : 0 < t) :
    Seed.weight E A δ t p v = Seed.weight E A δ t q u := by
  have hs : p.resolver.shift v = q.resolver.shift u := by
    rw [Sample.resolver_shift,Sample.resolver_shift,hv]
  have hr : p.resolver.R v = q.resolver.R u := by
    have h := p.resolver.eqn v
    rw [hh,hs] at h
    exact h.unique (q.resolver.eqn u)
  have he (k : ℕ) : p.energy v k = q.energy u k := by
    rw [Sample.energy,Sample.energy,Resolver.energyAt,Resolver.energyAt,hr,hs]
  have hl : low p v δ t = low q u δ t := by
    ext k
    rw [mem_low _ _ _ ht,mem_low _ _ _ ht,he]
  have hd : p.damped v = q.damped u := by
    have h := p.damped_spec v
    rw [hh] at h
    exact h.unique (q.damped_spec u)
  simp only [Seed.weight,TraceOverlap.square,hl,hd,Sample.basis,Source.basis_apply,hr]

theorem pinned_inverse {g : ℝ} (hg : 0 < g) (ht : 0 < t) (u : ℝ) :
    LocalAverage.inverse (pin l v) () P (g/t) 1 u = LocalAverage.inverse l v P (g/t) 1 u := by
  have ha := (LocalAverage.spec (pin l v) () P (div_pos hg ht) zero_lt_one
    (Complex.ofReal_im u).ge).1
  have hb := (LocalAverage.spec l v P (div_pos hg ht) zero_lt_one
    (Complex.ofReal_im u).ge).1
  exact ha.unique hb

theorem pinned_jump (b : Sample Z) {g : ℝ} (hg : 0 < g) (ht : 0 < t) :
    jump (pin l v) (pin b v) () P g t 1 = jump l b v P g t 1 := by
  funext u
  rw [jump,jump,pinned_inverse _ _ hg ht,pinned_inverse _ _ hg ht]

end Critical.Collar
