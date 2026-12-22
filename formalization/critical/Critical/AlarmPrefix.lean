import Critical.AlarmBound

/-! First-exit induction for the actual pre-change events. A common
large-cutoff threshold suffices for all levels and centers. The
projections and convergence assertions need only be supplied before
the first possible failure. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {β : ℝ} {s : Setup β} {m : Method s}

structure Course (Z : Type) [MeasurableSpace Z] {β : ℝ} {s : Setup β} (m : Method s) where
  i : Cutoff
  x : ℝ
  N : ℝ
  τ : ℝ
  r : Mesh s N τ
  a : RealAxis.HeatSymbol
  pre : ℕ → Sample Z

namespace Course
variable (p : Course Z m)

def site (j : ℕ) (u : Fin (p.r.tiles j).n) : Site Z m :=
  ⟨p.i,p.x,p.N,p.τ,p.r,p.a,j,p.pre j,(p.r.tiles j).center u⟩

def safe (μ : Measure Z) (j : ℕ) :=
  ∀ u, μ.real (p.site j u).event ≤ deviation p.i p.x p.τ (p.r.t (j+1))

end Course

variable {μ : Measure Z} {valid : Course Z m → Prop} {J : ℝ}

structure Visit (μ : Measure Z) (valid : Course Z m → Prop) where
  p : Course Z m
  allowed : valid p
  j : ℕ
  inside : j < p.r.k
  u : Fin (p.r.tiles j).n
  past : ∀ i < j, p.safe μ i

def Visit.site (v : Visit μ valid) := v.p.site v.j v.u

/-- Only compactness along diverging sequences is required. This
allows extraction of limiting macroscopic positions and separation
of the microscopic and macroscopic cases. -/
def Prefix (μ : Measure Z) (valid : Course Z m → Prop) (J : ℝ) :=
  ∀ v : ℕ → Visit μ valid, Tendsto (fun n => (v n).p.i.length) atTop atTop →
    ∃ (ρ : ℕ → ℕ) (M : ℝ)
      (d : Statistics (fun _ => μ) (fun n => (v (ρ n)).site) M),
      StrictMono ρ ∧ Compactness d J

theorem Prefix.uniform [IsProbabilityMeasure μ] (h : Prefix μ valid J)
    (hH : 100 < m.H) (hJ : 6*(10*s.δ)*J < 1/100) :
    ∃ T : ℝ, ∀ p : Course Z m, valid p → T ≤ p.i.length → ∀ j < p.r.k, p.safe μ j := by
  have ha : ∃ T : ℝ, ∀ v : Visit μ valid, T ≤ v.p.i.length →
      μ.real v.site.event ≤ deviation v.p.i v.p.x v.p.τ (v.p.r.t (v.j+1)) := by
    by_contra! hfail
    choose v hv he using fun n : ℕ => hfail n
    have hl := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
    obtain ⟨ρ,M,d,_,hd⟩ := h v hl
    obtain ⟨n,hn⟩ := (hd.estimate hH hJ).exists
    exact not_le_of_gt (he (ρ n)) hn
  obtain ⟨T,ht⟩ := ha
  refine ⟨T,?_⟩
  intro p hp hL j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj u
    exact ht ⟨p,hp,j,hj,u,fun i hi => ih i hi (hi.trans hj)⟩ hL

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {L B N c x : ℝ} {i : Cutoff} {G : KineticMatrix} (hG : matrixCube G (1/8))

def physical (L B N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Mesh q.setup N (micro L B i)) : Course (Space Ω) m :=
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := m.rule W r a ⌊i.length⌋₊
  ⟨i,x,N,micro L B i,r,a,fun j => (((f.flow r hn d).layer d j).start)⟩

def Numbers (L B N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) :=
  ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
    ∀ j < r.k, (physical W φ m L B N i c x hG hn r).safe (law P : Measure (Space Ω)) j

def LocalAverages (L B N : ℝ) (i : Cutoff) (c : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) :=
  ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
    let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
    let a := matrixHeat G hG
    let f := m.rule W r a ⌊i.length⌋₊
    ∀ j < r.k,
      let l := (f.flow r hn d).layer d j
      let z := ((f.paint r hn d).masks r).cell j
      Seed.Local (law P : Measure (Space Ω)) l z ((r.tiles j).region (q.R*N))
        (q.A N (r.t (j+1))) q.δ ((r.t (j+1))^2*Real.exp (-N))

variable {W φ m hG}

theorem Numbers.trials (ha : Numbers W φ m L B N i c x hG)
    (hb : LocalAverages W φ m L B N i c hG) : Trials W φ q m L B N i c x hG :=
  fun hn r j hj => ⟨ha hn r j hj,hb hn r j hj⟩

theorem Prefix.trials {valid : Course (Space Ω) m → Prop}
    (h : Prefix (law P : Measure (Space Ω)) valid J)
    (hH : 100 < m.H) (hJ : 6*(10*q.setup.δ)*J < 1/100) :
    ∃ T : ℝ, ∀ (L B N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)), T ≤ i.length →
      (∀ hn r, valid (physical W φ m L B N i c x hG hn r)) →
      Numbers W φ m L B N i c x hG := by
  obtain ⟨T,hT⟩ := h.uniform hH hJ
  exact ⟨T,fun _ _ _ _ _ _ _ _ hl hv hn r => hT _ (hv hn r) hl⟩

end Critical.Shield.Alarm

