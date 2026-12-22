import Critical.LocalMaskFactor

/-! Spectral observables for the replayed mask. A fixed mask gives
exactly the same bounded potential and principal part, so the positive
shift, its inverse and the selected ordered eigenvectors all agree. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

def live : CutLayer (Space Ω) (r.tiles j).n :=
  (((m.rule W r a n).flow r hn (original W φ i B c d)).layer (original W φ i B c d) j)

def cellsAt : CellsData (Space Ω) (r.tiles j).n :=
  (((m.rule W r a n).paint r hn (original W φ i B c d)).masks r).cell j

def staged (k : ℕ) : CutLayer (Tape j) (r.tiles k).n :=
  (((m.replay r a j n).flow r hn (base i B c d j)).layer (base i B c d j) k)

def panel (k : ℕ) : CellsData (Tape j) (r.tiles k).n :=
  (((m.replay r a j n).paint r hn (base i B c d j)).masks r).cell k

private theorem coincide {k : ℕ} (hk : k ≤ j) (u : Space Ω) :
    ((m.replay r a j n).paint r hn (base i B c d j)).m k (m.data W φ i r j u) =
      ((m.rule W r a n).paint r hn (original W φ i B c d)).m k u := by
  have he := m.same_start W φ i r B c d a hn j k hk u
  let v := m.data W φ i r j u
  let p := m.startAt i r B c d a hn j k
  let b := m.prior W r a hn (original W φ i B c d) k
  have hh : (m.test r a n k p).F v = (m.test r a n k b).F u := by
    change p.A v = b.A u at he
    funext y
    simp only [test,Frozen.guarded,Probes.run,he]
  rw [Rule.equation,Rule.equation]
  ext z
  change ψ ((m.test r a n k p).smooth m.d _ v z + j₀ (jitter r j n k (m.data W φ i r j u) z)) =
    ψ ((m.test r a n k b).smooth m.d _ u z + j₀ (m.input W r n k u z))
  rw [m.jitter_data W φ i r j hk,Choice.smooth,Choice.smooth]
  simp only [hh]


private theorem same_correction {k : ℕ} (hk : k ≤ j) (u : Space Ω)
    (x : Cells.Mask (r.tiles k).n) :
    (m.staged i r B c d a hn j k).U x (m.data W φ i r j u) =
      (m.live W φ i r B c d a hn k).U x u := by
  let p := m.panel i r B c d a hn j k
  let q := m.cellsAt W φ i r B c d a hn k
  have he : p.m (m.data W φ i r j u) = q.m u := m.coincide W φ i r B c d a hn j hk u
  have hm : p.K x (m.data W φ i r j u) = q.K x u := by
    simp only [CellsData.K,he]
    all_goals rfl
  exact congrArg (Screen.correction s.M (r.t (k+1)) (m.staged i r B c d a hn j k).Φ) hm

theorem same_potential (u : Space Ω) (k : ℕ) (hk : k ≤ j) :
    ∀ x : Cells.Mask (r.tiles k).n,
    ((m.staged i r B c d a hn j k).sample x).V (m.data W φ i r j u) =
      ((m.live W φ i r B c d a hn k).sample x).V u := by
  induction k with
  | zero =>
    intro x
    exact congrArg ((base i B c d j).V (m.data W φ i r j u) + ·)
      (m.same_correction W φ i r B c d a hn j hk u x)
  | succ k ih =>
    intro x
    exact congrArg₂ (· + ·) (ih (Nat.le_of_succ_le hk) (fun _ => true))
      (m.same_correction W φ i r B c d a hn j hk u x)

theorem same_sample (u : Space Ω) (x : Cells.Mask (r.tiles j).n) :
    ((m.staged i r B c d a hn j j).sample x).A (m.data W φ i r j u) =
      ((m.live W φ i r B c d a hn j).sample x).A u := by
  have hr : ((m.staged i r B c d a hn j j).sample x).ref =
      ((m.live W φ i r B c d a hn j).sample x).ref :=
    ((m.replay r a j n).principal r hn (base i B c d j) j).trans
      ((m.rule W r a n).principal r hn (original W φ i B c d) j).symm
  rw [Sample.A,Sample.A,hr,m.same_potential W φ i r B c d a hn j u j le_rfl x]

theorem same_damped (u : Space Ω) (x : Cells.Mask (r.tiles j).n) :
    ((m.staged i r B c d a hn j j).sample x).damped (m.data W φ i r j u) =
      ((m.live W φ i r B c d a hn j).sample x).damped u := by
  have he := ((m.staged i r B c d a hn j j).sample x).damped_spec (m.data W φ i r j u)
  rw [m.same_sample W φ i r B c d a hn j u x] at he
  exact he.unique (((m.live W φ i r B c d a hn j).sample x).damped_spec u)

private theorem weights {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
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

theorem same_weight (u : Space Ω) (x : Cells.Mask (r.tiles j).n)
    (E : Set UnitTorus) (A δ : ℝ) :
    Seed.weight E A δ (r.t (j+1)) ((m.staged i r B c d a hn j j).sample x)
      (m.data W φ i r j u) =
    Seed.weight E A δ (r.t (j+1)) ((m.live W φ i r B c d a hn j).sample x) u :=
  weights _ _ _ _ (m.same_sample W φ i r B c d a hn j u x)
    (m.same_potential W φ i r B c d a hn j u j le_rfl x) E A δ (r.pos _)

end Method
end Critical.Shield
