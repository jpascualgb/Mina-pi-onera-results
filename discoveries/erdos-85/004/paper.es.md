[Índice](../../../README.es.md) · Español / [English](paper.en.md)

# Al menos cuatro eliminaciones adicionales para reparar un grafo de 81 vértices

**Pascual · Mina π-onera**  
Nota 004 · Erdős 85 · Resultado parcial

Sea G un grafo simple no dirigido de 81 vértices, de grado mínimo al menos 9 y sin ciclos de longitud cuatro, incluso con cuerdas. Retiramos un vértice v de grado exactamente 9. Sea F cualquier grafo simple sobre los 80 vértices restantes, de grado mínimo al menos 9 y sin ciclos de longitud cuatro. Se permite añadir aristas en cualquier parte del grafo.

**Al menos cuatro aristas de G−v tienen que faltar en F.** Las nueve aristas incidentes en v quedan fuera de la cuenta.

Solicitamos que se vincule este avance con la [nota 002](https://github.com/jpascualgb/Mina-pi-onera-results/blob/main/discoveries/erdos-85/002/paper.es.md), que demostró que hacían falta al menos tres eliminaciones adicionales. La [nota 003](https://github.com/jpascualgb/Mina-pi-onera-results/blob/main/discoveries/erdos-85/003/paper.es.md) descartó una distribución concreta cuando se eliminan exactamente tres. El nuevo resultado excluye todas las distribuciones con tres eliminaciones.

### Idea del argumento

Llamamos S a los nueve vecinos originales de v y T a los otros 71 vértices. Para cada vértice de S, su bloque está formado por sus vecinos originales en T. Los bloques son disjuntos, pues un vecino compartido formaría con v un ciclo de cuatro.

Supongamos que se eliminan exactamente tres aristas adicionales. La reducción formal deja dos casos. En ambos se pierde una sola arista entre S y T. Sean x e y sus extremos en S y T respectivamente. Las condiciones comunes obligan a que y tuviera al menos nueve vecinos en T, uno de ellos sin vecino original en S. Al contar caminos de dos pasos desde y se deduce que el bloque de x tiene a lo sumo siete vértices. El grado mínimo y la prohibición de ciclos de cuatro exigen al menos siete.

Desde esos siete vértices salen al menos 57 incidencias hacia T. Sus destinos son distintos porque dos orígenes que compartieran destino formarían un ciclo de cuatro con x. Pero las restricciones sobre los bloques originales, las nuevas aristas y la paridad dejan al menos 15 destinos fuera de alcance. En el grafo original G quedan a lo sumo 56 destinos posibles en T. Esta contradicción excluye ambos casos.

Para ver de dónde salen los 15 destinos excluidos, llamemos B a ese bloque de siete vértices. Como cada destino recibe a lo sumo una incidencia desde B, podemos contar cuántos vértices de cada bloque quedan sin alcanzar. Dentro de B queda al menos uno, pues cada arista interna aporta dos incidencias. El vecino original p de x en S aporta un bloque completo de al menos siete destinos excluidos. Por el lema `partner07`, existe una nueva arista xw dentro de S tal que B alcanza a lo sumo un vértice del bloque de w.

Si el bloque de w tiene al menos ocho vértices, las pérdidas suman al menos 1 + 7 + 7 = 15. Si tiene siete, contamos además el bloque de un vértice aislado en el grafo original sobre S. Ese bloque tiene ocho vértices y desde B se alcanzan a lo sumo siete. Las pérdidas suman al menos 1 + 7 + 6 + 1 = 15. Los bloques contados son distintos y disjuntos. El lema `scarce07` exige que las pérdidas sumen menos de 15, lo cual da la contradicción.

El resultado es una condición necesaria. No establece que cuatro eliminaciones basten, que G o F existan ni que se cumpla la monotonía eventual del problema 85.

### Evidencia formal y atribución

El teorema en Lean 4.35.0 es `Mine.fourDeletions`. La reducción común usa `Mine.twoCases06` y los recuentos finales usan `Mine.large07` y `Mine.matched07`. Ambos comprobadores de Lean aceptaron el certificado en la ejecución privada. Solo se registraron los axiomas `propext`, `Classical.choice` y `Quot.sound`.

Pascual dirigió el proyecto. Informes anteriores de Astra y Terra contribuyeron a las reducciones. Codex desarrolló el argumento final y las fuentes de Lean y redactó ambas versiones con asistencia de IA. No se reivindica prioridad ni revisión humana independiente.

Huella SHA-256 del certificado exportado `14f33f009e45b2b331a3173cddf5258eec51c6a7909d33c1dfc01faa04891674`.

Certificado de esta versión, con paréntesis en las proyecciones de las líneas 89 y 90 de Four07.lean.

### Alcance y referencias

La [nota 002](../002/lean/Three.lean#L53) usa las mismas hipótesis. La [nota 003](../003/lean/Case03.lean#L70) supone tres eliminaciones y dos condiciones adicionales. Aquí se excluyen las tres eliminaciones sin exigir esas dos condiciones. La referencia 1 formula la pregunta general. La 2 estudia añadir un vértice y la 3 restringe las nuevas aristas a los vecinos del vértice retirado en una familia de grafos de polaridad. Nuestro resultado permite añadir aristas entre cualesquiera supervivientes. El texto resume la prueba formal. Ambos comprobadores comparten el núcleo de Lean.

1. [Formal Conjectures, Erdős 85](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/85.lean).
2. [Walters et al., #43623](https://github.com/rjwalters/lean-genius/issues/43623).
3. [Walters et al., 2d48a5307e](https://github.com/rjwalters/lean-genius/commit/2d48a5307e).

[Lean](lean/Four07.lean#L70) · [Lean 4.35.0](lean/verificacion.txt)

    python lean/verificar.py /path/to/lean-4.35.0/bin

