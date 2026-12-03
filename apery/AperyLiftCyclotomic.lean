import AperyLiftLocal
import AperyLiftEdge
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

namespace AperyLiftCyclotomic
open Polynomial AperyVariation AperyLiftLocal

abbrev Ext (R : Type*) [CommRing R] := AdjoinRoot (cyclotomic 5 R)
noncomputable abbrev incl (R : Type*) [CommRing R] := AdjoinRoot.of (cyclotomic 5 R)
noncomputable abbrev root (R : Type*) [CommRing R] := AdjoinRoot.root (cyclotomic 5 R)

theorem phi_root (R : Type*) [CommRing R] : phi (root R)=0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have c := AdjoinRoot.mk_self (f:=cyclotomic 5 R)
  conv at c => lhs; arg 2; rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ,map_add,map_pow,map_one,AdjoinRoot.mk_X,pow_zero,pow_one,
    Finset.sum_range_zero,zero_add] at c
  dsimp only [phi,root]
  linear_combination c

theorem incl_injective (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective (incl R) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hn
  have h : AdjoinRoot.mk (cyclotomic 5 R) (C r)≠0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt (cyclotomic.monic 5 R)
      (C_ne_zero.mpr hn) (by rw [natDegree_C,natDegree_cyclotomic]; decide)
  exact h hr

noncomputable def transport {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Ext R →+* Ext S :=
  AdjoinRoot.map f _ _ (by rw [map_cyclotomic])

@[simp] theorem transport_root {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    transport f (root R)=root S := AdjoinRoot.map_root ..

@[simp] theorem transport_incl {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    transport f (incl R x)=incl S (f x) := AdjoinRoot.map_of ..

theorem transport_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) : Function.Injective (transport f) := by
  have comm : (transport f).comp (AdjoinRoot.mk (cyclotomic 5 R)) =
      (AdjoinRoot.mk (cyclotomic 5 S)).comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro r
      exact (transport_incl f r).trans (by simp)
    · exact (transport_root f).trans (by simp)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u,rfl⟩ := (AdjoinRoot.mk_surjective (g:=cyclotomic 5 R)) x
  change ((transport f).comp (AdjoinRoot.mk _)) u=0 at hx
  rw [comm] at hx
  change AdjoinRoot.mk (cyclotomic 5 S) (u.map f)=0 at hx
  apply AdjoinRoot.mk_eq_zero.mpr
  exact (map_dvd_map f hf (cyclotomic.monic 5 R)).mp (by simpa only [map_cyclotomic] using AdjoinRoot.mk_eq_zero.mp hx)

instance : Fact (Irreducible (cyclotomic 5 ℚ)) := ⟨cyclotomic.irreducible_rat (by decide)⟩

#print axioms phi_root
#print axioms transport_injective
end AperyLiftCyclotomic
